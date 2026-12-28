module

public import Proof.Cross

@[expose] public section

open Lean.Grind Std Cross
set_option maxHeartbeats 1200000

namespace Grid
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {E A H : Type}

/-- Pointwise data from the score, at the original witness, not the
representative of a merged bin. read is the radius at the atom. -/
structure Trace (D K read : Nat → R) (b : R) (i j : Nat) : Prop where
  strict : i < j
  passes : ∀ k, i ≤ k → k ≤ j →
    ∃ a c d L z, Check.Pass (D k) (K k) a c d L z ∧ z ≤ b ∧
    (k = i → K k*b < a) ∧ (i < k → a ≤ 193*b) ∧
    ∃ v, v ≤ b ∧ c - read k ≤ D k*v ∧ read k - c ≤ D k*v

theorem pattern {D K read : Nat → R} {b : R} {i j : Nat}
    (d : ∀ k, 0 ≤ D k) (t : Trace D K read b i j) : Check.Pattern D K read b i j := by
  have ij := Nat.le_of_lt t.strict
  refine ⟨ij, ?_, ?_⟩
  · obtain ⟨a,c,x,l,z,h,hz,lo,_,v,hv,hd,_⟩ := t.passes i (Nat.le_refl _) ij
    have := OrderedRing.mul_le_mul_of_nonneg_left hv (d i)
    exact ⟨a,c,x,l,z,lo rfl,hz,h,by grind⟩
  · intro k lt le
    obtain ⟨a,c,x,l,z,h,hz,_,hi,v,hv,_,hd⟩ := t.passes k (Nat.le_of_lt lt) le
    have := OrderedRing.mul_le_mul_of_nonneg_left hv (d k)
    exact ⟨a,c,x,l,z,hi lt,hz,h,by grind⟩

/-- Distinct positions of one arithmetic grid are separated by its mesh.
The half-open convention also handles a shared boundary. -/
theorem sameRight {u v a b : R} (p : u-a < b ∧ b ≤ u)
    (q : v-a < b ∧ b ≤ v) (spaced : u = v ∨ u+a ≤ v ∨ v+a ≤ u) :
    u = v := by grind

structure Layout (E A H R : Type) where
  row : E → H
  atRow : A → H
  right : E → R
  width : A → R
  point : A → R
  len : A → R

variable (p : Ledger E A R) (f : Layout E A H R)
structure Input (xs : List E) (ys : List A) (g : R) : Prop where
  nd : xs.Nodup
  pos : ∀ a ∈ ys, 0 < p.scale a
  free : ∀ a ∈ ys, 0 ≤ f.len a
  budget : ∀ a ∈ ys, p.budget a = f.len a
  d : ∀ i, 0 ≤ p.D i
  k : ∀ i, 4*p.D i + 1024 ≤ p.K i
  paid : ∀ e ∈ xs, ∀ a ∈ ys, p.debit e a ≠ 0 →
    p.debit e a = f.len a ∧ f.row e = f.atRow a ∧ p.b e = p.scale a ∧
    (f.right e - f.width a < f.point a ∧ f.point a ≤ f.right e) ∧
    Trace p.D p.K (p.read a) (p.scale a) (p.early e) p.late
  spacing : ∀ e ∈ xs, ∀ t ∈ xs, ∀ a ∈ ys, f.row e = f.row t →
    p.b e = p.scale a → p.b t = p.scale a →
    f.right e = f.right t ∨ f.right e + f.width a ≤ f.right t ∨
    f.right t + f.width a ≤ f.right e
  key : ∀ e ∈ xs, ∀ t ∈ xs, f.row e = f.row t → p.b e = p.b t →
    f.right e = f.right t → p.early e = p.early t → e = t
  cells : ∀ e ∈ xs, (2:R)^115*g*g*tot ys (p.debit e) = p.b e

theorem ledger {xs : List E} {ys : List A} {g : R}
    (h : Input p f xs ys g) : Valid p xs ys g := by
  refine ⟨h.nd,h.pos,?_,h.d,h.k,?_,?_,?_,?_⟩
  · intro a ha
    rw [h.budget a ha]; exact h.free a ha
  · intro e he a ha
    rw [h.budget a ha]
    by_cases z : p.debit e a = 0
    · rw [z]; exact h.free a ha
    · rw [(h.paid e he a ha z).1]; grind
  · intro e he a ha nz
    exact pattern h.d (h.paid e he a ha nz).2.2.2.2
  · intro a ha e he t ht ne nt i
    obtain ⟨_,re,be,me,_⟩ := h.paid e he a ha ne
    obtain ⟨_,rt,bt,mt,_⟩ := h.paid t ht a ha nt
    have row := re.trans rt.symm
    exact h.key e he t ht row (be.trans bt.symm)
      (sameRight me mt (h.spacing e he t ht a ha row be bt)) i
  · intro e he
    rw [h.cells e he]; grind

end Grid
