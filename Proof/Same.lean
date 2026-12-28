module

public import Proof.Glue

@[expose] public section

open Lean.Grind Std Cross
namespace Rounds
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {S C : Type}

-- B counts the double-visit pairs with multiplicities across rows.
-- The two different lower bounds for hitting marks are not interchangeable.
theorem sameRound (d : Draw S R) (p : S → Pieces C R)
    (U inv W g length B heavy light : R)
    (_u : 1 ≤ U) (ri : inv * U = 1) (pi : 0 ≤ inv)
    (gp : 0 ≤ g) (wp : 0 ≤ W) (len : length ≤ 8*W)
    (twice : U * heavy ≤ 2*B)
    (doubleVisits : B ≤ 2^116*g*length)
    (pos : ∀ s ∈ d.samples, 0 ≤ d.prob s) (one : tot d.samples d.prob = 1)
    (hit : light ≤ 5 * avg d d.z)
    (used : avg d d.y ≤ inv*(2^107*g*W))
    (slices : ∀ s ∈ d.samples, Slices (p s) (d.z s) (d.y s) g inv W 1) :
    heavy + light ≤ 2^205*W*g*inv := by
  have lim := OrderedRing.mul_le_mul_of_nonneg_left len gp
  have mult := OrderedRing.mul_le_mul_of_nonneg_left twice pi
  have cost : B ≤ 2^119*g*W := by grind
  have hb := OrderedRing.mul_le_mul_of_nonneg_left cost pi
  have eq : inv*(U*heavy) = heavy := by rw [← Semiring.mul_assoc,ri]; grind
  have first : heavy ≤ 2^120*g*W*inv := by grind
  have samp : Sample d 0 (avg d d.z) (inv*(2^107*g*W)) (8*g*inv*W*1) := by
    refine ⟨pos,one,rfl,?_,used,fun s hs => charge (slices s hs)⟩
    have m := mono d.samples (f := fun _ => (0:R)) (g := fun s => d.prob s * d.z s)
       (fun i hi => OrderedRing.mul_nonneg (pos i hi) (slices i hi).nonneg.2.1)
    rw [zero d.samples (fun _ _ => rfl)] at m
    unfold avg
    grind
  have h := (sampling samp).2
  have nonneg := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg gp wp) pi
  grind
end Rounds
