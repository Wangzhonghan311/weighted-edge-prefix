module

public import Proof.Rounds

@[expose] public section

open Lean.Grind Std Cross
set_option maxHeartbeats 1400000
namespace Rounds
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {I E A : Type}

/-- k = ceil(log2 T) - 1. F of the paper with argument k + 1. -/
def envelope (k : R) := 2*k^3+24*k^2+108*k+188
theorem drop (x : R) : 2*envelope x = 2*(x+3)^3 + envelope (x+1) := by
  unfold envelope; grind
def nr : Nat → R
  | 0 => 0
  | n+1 => nr n + 1
theorem natural_pos (k : Nat) : (0:R) ≤ (nr (k):R) := by
  induction k with
  | zero => simp [nr]
  | succ n ih => rw [nr]; grind
theorem cube (x : R) (h : 0 ≤ x) : 0 ≤ x^3 := by
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h h) h
  grind
theorem positive (x : R) (h : 0 ≤ x) : 0 ≤ envelope x := by
  have := OrderedRing.mul_nonneg h h
  have := cube x h
  unfold envelope; grind
theorem twoPow (k : Nat) : 0 ≤ (2:R)^k := by
  induction k with
  | zero => grind
  | succ n ih =>
    rw [Semiring.pow_succ]
    grind

/-- Leave out any unused dyadic bins. -/
theorem skip (x : R) {k l : Nat} (kl : k ≤ l)
    (h : 2^l*x ≤ 3*envelope (nr (l):R)) : 2^k*x ≤ 3*envelope (nr (k):R) := by
  induction kl with
  | refl => exact h
  | @step t htle ih =>
    apply ih
    have hp := natural_pos (R:=R) t
    have hc := cube ((nr (t):R)+3) (by grind)
    have hd := drop (nr (t):R)
    rw [Semiring.pow_succ, nr] at h
    grind

/- The rounds are enumerated from smallest to largest T. The three
local conditions are g=k+3, at most one round per dyadic bin and
2^k/U≤3. No infinite sums. -/
variable (b : Book I E A R) (idx : I → Nat)
theorem bins (xs : List I)
    (order : xs.Pairwise (fun i j => idx i < idx j))
    (geom : ∀ i ∈ xs, b.g i = (nr (idx i):R)+3)
    (size : ∀ i ∈ xs, 2^(idx i)*b.invU i ≤ 3)
    (k : Nat) (lower : ∀ i ∈ xs, k ≤ idx i) :
    2^k*tot xs (scale b) ≤ 3*envelope (nr (k):R) := by
  induction xs generalizing k with
  | nil =>
    have hp := positive (nr (k):R) (natural_pos k)
    rw [nil]; grind
  | cons a l ih =>
    rw [List.pairwise_cons] at order
    have incl : ∀ i ∈ l, i ∈ a::l := fun i hi => List.mem_cons_of_mem _ hi
    have ha : a ∈ a::l := by simp
    apply skip _ (lower a ha)
    have ht := ih order.2 (fun i hi => geom i (incl i hi))
      (fun i hi => size i (incl i hi)) (idx a+1) order.1
    rw [Semiring.pow_succ, nr] at ht
    have hg := geom a ha
    have hn := natural_pos (R:=R) (idx a)
    have pos := cube (b.g a) (by grind)
    have hs := OrderedRing.mul_le_mul_of_nonneg_left (size a ha) pos
    have hd := drop (nr (idx a):R)
    rw [cons]
    unfold scale at *
    rw [hg] at hs ⊢
    grind

theorem finite564 (xs : List I)
    (order : xs.Pairwise (fun i j => idx i < idx j))
    (geom : ∀ i ∈ xs, b.g i = (nr (idx i):R)+3)
    (size : ∀ i ∈ xs, 2^(idx i)*b.invU i ≤ 3) :
    tot xs (scale b) ≤ 564 := by
  have h := bins b idx xs order geom size 0 (fun _ _ => Nat.zero_le _)
  unfold envelope at h
  simp [nr] at h
  grind
end Rounds
