/-
Proposition 10. Fix a row l, a common time u, one residue class, and
at most one representative of each scale. Work on the actual list of
opposite rows still waiting or unfinished. The assumptions below are
the local length, projection, and radius estimates in the proof.
-/
import Std
open Lean.Grind Std
set_option maxHeartbeats 1500000
namespace Overlap
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {M Row : Type}

structure Trace (R : Type) where
  steps : Nat
  dist : Nat → R
  radius : Nat → R
  spent : Nat → R
  own : Nat → R
  other : Nat → R

/-- The sequence starts at the larger mark and ends at the smaller one.
The threshold q is K b_A/16. The membership-only inequality in share
uses the end of each step. -/
structure Valid (t : Trace R) (D q : R) : Prop where
  dpos : 0 ≤ D
  zero : t.spent 0 = 0
  nonneg : ∀ k, k ≤ t.steps → 0 ≤ t.spent k
  sum : ∀ k, k < t.steps → t.spent (k+1) = t.spent k + t.own k
  high : ∀ k, k ≤ t.steps → 8*q ≤ t.radius k
  reverse : ∀ k, k < t.steps →
    t.dist k ≤ t.dist (k+1) + t.own k + t.other k
  share : ∀ k, k < t.steps → 8*t.dist (k+1) < t.radius (k+1) →
    t.other k ≤ D*t.own k
  terminal : t.dist t.steps + (1+D)*t.spent t.steps < q

theorem traceBack {D q : R} {t : Trace R} (h : Valid t D q)
    (hq : 0 < q) : t.dist 0 < t.radius 0 := by
  have inductionStep : ∀ n, n ≤ t.steps →
      t.dist n+(1+D)*t.spent n<q → t.dist 0+(1+D)*t.spent 0<q := by
    intro n
    induction n with
    | zero => exact fun _ s => s
    | succ k ih =>
      intro hkn step
      have ht := h.high (k+1) hkn
      have pos := OrderedRing.mul_nonneg (show 0≤1+D by have := h.dpos; grind)
        (h.nonneg (k+1) hkn)
      have share := h.share k hkn (by grind)
      have reverse := h.reverse k hkn
      have add := h.sum k hkn
      have mult : (1+D)*t.spent (k+1) =
          (1+D)*t.spent k+t.own k+D*t.own k := by rw [add]; grind
      exact ih (by omega) (by grind)
  have ini := inductionStep _ (Nat.le_refl _) h.terminal
  have hv := h.high 0 (Nat.zero_le _)
  rw [h.zero] at ini
  grind

structure Data (R M Row : Type) where
  b : M → R
  birth : M → Nat
  elapsed : M → R
  off : M → R
  limit : M → R
  projected : M → Row → R
  fromCenter : M → Row → R
  pending : M → List Row
  ball : M → List Row

variable (p : Data R M Row) (D : R) (T U : Nat)

/-- limit A = eta*b_A, off A is the distance of l from the winning
endpoint projected at birth, projected A j is the distance of row j
from row l at time u projected to A, fromCenter A j is the distance
of row j from the winning endpoint in that projection. -/
structure Facts : Prop where
  size : ∀ A, (p.ball A).length < T
  plenty : ∀ A, U ≤ 4*(p.pending A).length
  unique : ∀ A, (p.pending A).Nodup
  monotone : ∀ A C, p.birth C ≤ p.birth A → p.elapsed A ≤ p.elapsed C
  second : ∀ A, p.limit A ≤ 32*p.elapsed A
  upper : ∀ A, p.elapsed A ≤ D*p.b A
  farScales : ∀ A C, p.b C < p.b A → 32*(D*p.b C) < p.limit A
  farProjection : ∀ A C, p.b C < p.b A →
    16*((D+66)*p.b C) < p.limit A
  active : ∀ A, 8*p.off A < p.limit A
  positive : ∀ A, 0 < p.limit A
  other : ∀ A j, j ∈ p.pending A →
    p.limit A < p.fromCenter A j ∧ p.projected A j ≤ (D+66)*p.b A
  project : ∀ A C j, p.birth A < p.birth C →
    p.fromCenter A j ≤ p.off A + p.projected C j
  path : ∀ A C j, p.b C < p.b A → p.birth A < p.birth C → j ∈ p.pending C →
    ∃ (t : Trace R) (q : R), 0 < q ∧ Valid t D q ∧
      (t.dist 0 < t.radius 0 → j ∈ p.ball A)

theorem order (facts : Facts p D T U) {A C : M}
    (smaller : p.b C < p.b A) : p.birth A < p.birth C := by
  by_cases rev : p.birth C ≤ p.birth A
  · have same := facts.monotone A C rev
    have first := facts.second A
    have next := facts.upper C
    have apart := facts.farScales A C smaller
    grind
  · omega

theorem disjoint (facts : Facts p D T U) {A C : M}
    (smaller : p.b C < p.b A) (j : Row) (ja : j ∈ p.pending A)
    (jc : j ∈ p.pending C) : False := by
  have ord := order p D T U facts smaller
  have near := facts.active A
  have far := (facts.other A j ja).1
  have bound := (facts.other C j jc).2
  have proj := facts.project A C j ord
  have gap := facts.farProjection A C smaller
  have pos := facts.positive A
  grind

theorem inBall (facts : Facts p D T U) {A C : M}
    (smaller : p.b C < p.b A) {j : Row} (jc : j ∈ p.pending C) : j ∈ p.ball A := by
  have ord := order p D T U facts smaller
  rcases facts.path A C j smaller ord jc with ⟨t,q,hq,h,belongs⟩
  exact belongs (traceBack h hq)

theorem stack (facts : Facts p D T U) (l : List M)
    (sorted : l.Pairwise (fun A C => p.b C < p.b A)) :
    (l.map p.pending).flatten.Nodup ∧
        l.length * U ≤ 4*(l.map p.pending).flatten.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.pairwise_cons.mp sorted with ⟨before,tail⟩
    rcases ih tail with ⟨nd,amount⟩
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    constructor
    · refine List.nodup_append.mpr ⟨facts.unique x,nd,?_⟩
      intro a ha b hb eq
      rcases List.mem_flatten.mp hb with ⟨ys,hy,hb'⟩
      rcases List.mem_map.mp hy with ⟨z,hz,hze⟩
      subst ys
      subst b
      exact disjoint p D T U facts (before z hz) a ha hb'
    · have hx := facts.plenty x
      rw [Nat.succ_mul]
      omega

theorem thirteen (facts : Facts p D T U) (ratio : T ≤ 3*U)
    (hu : 0<U) (l : List M)
    (sorted : l.Pairwise (fun A C => p.b C < p.b A)) : l.length ≤ 13 := by
  cases l with
  | nil => simp
  | cons x xs =>
    rcases List.pairwise_cons.mp sorted with ⟨before,tail⟩
    rcases stack p D T U facts xs tail with ⟨nd,amount⟩
    have inside : (xs.map p.pending).flatten ⊆ p.ball x := by
      intro j mem
      rcases List.mem_flatten.mp mem with ⟨ys,hy,hj⟩
      rcases List.mem_map.mp hy with ⟨z,hz,hze⟩
      subst ys
      exact inBall p D T U facts (before z hz) hj
    have bound := nd.length_le_of_subset inside
    have size := facts.size x
    have mul : xs.length * U ≤ 12 * U := by omega
    have many : xs.length ≤ 12 := Nat.le_of_mul_le_mul_right mul hu
    simp only [List.length_cons]
    omega

#print axioms traceBack
#print axioms order
#print axioms disjoint
#print axioms inBall
#print axioms thirteen
end Overlap
