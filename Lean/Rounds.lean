import Cross

open Lean.Grind Std Cross
set_option maxHeartbeats 1600000
namespace Rounds
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {I E A : Type}

/-- Rows are early rounds and columns late rounds. off-pair entries vanish.
invU denotes 1/U. 'slots' counts a unit of first-term expense per
eligible pair; no such multiplier is allowed on the Y term. -/
structure Book (I E A R : Type) where
  g : I → R
  invU : I → R
  slots : I → I → R
  marks : I → I → R
  caught : I → I → R
  Y : I → I → R
  labels : I → Ledger E A R
  events : I → List E
  atoms : I → List A

variable (b : Book I E A R) (L : List I) (W : R)
structure Good : Prop where
  pW : 0 ≤ W
  pg : ∀ i ∈ L, 1 ≤ b.g i
  pU : ∀ i ∈ L, 0 ≤ b.invU i
  later : ∀ i ∈ L, tot L (b.slots i) ≤ b.g i
  hit : ∀ i ∈ L, ∀ j ∈ L, b.marks i j ≤ 2 * b.caught i j
  transfer : ∀ i ∈ L, ∀ j ∈ L, b.caught i j ≤
    2^92*(8*b.g i*b.invU i*W*b.slots i j + b.invU j*b.Y i j)
  packed : ∀ j ∈ L, tot L (fun i => b.Y i j) ≤ tot (b.events j) (b.labels j).b
  geometry : ∀ j ∈ L, Valid (b.labels j) (b.events j) (b.atoms j) (b.g j)
  volume : ∀ j ∈ L, tot (b.atoms j) (b.labels j).budget ≤ 32*W*(128*b.g j)

def scale (i : I) := b.g i ^ 3 * b.invU i
def first (i j : I) := 8*b.g i*b.invU i*W*b.slots i j
def second (i j : I) := b.invU j*b.Y i j

theorem row (h : Good b L W) (i : I) (hi : i ∈ L) :
    tot L (first b W i) ≤ 8*W*scale b i := by
  have hg := h.pg i hi
  have pos : (0:R) ≤ b.g i := by grind
  have pn := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show (0:R) ≤ 8 by grind) pos) (h.pU i hi)) h.pW
  have sq := OrderedRing.mul_le_mul_of_nonneg_left hg pos
  have t := h.later i hi
  have m := OrderedRing.mul_le_mul_of_nonneg_left (show tot L (b.slots i) ≤ b.g i*b.g i by grind) pn
  unfold first scale
  rw [times]
  grind

theorem col (h : Good b L W) (j : I) (hj : j ∈ L) :
    tot L (fun i => second b i j) ≤ 2^127*W*scale b j := by
  have hg := h.pg j hj
  have ht := allLabels (b.labels j) (b.events j) (b.atoms j) (b.g j) W
    (h.geometry j hj) (by grind) (h.volume j hj)
  have hs := h.packed j hj
  have m := OrderedRing.mul_le_mul_of_nonneg_left
    (show tot L (fun i => b.Y i j) ≤ 2^127*b.g j^3*W by grind) (h.pU j hj)
  unfold second scale
  rw [times]
  grind

theorem different (h : Good b L W) :
    tot L (fun i => tot L (b.marks i)) ≤ 2^93 * ((8+2^127)*W*tot L (scale b)) := by
  have m1 := mono L (fun i hi => row b L W h i hi)
  have m2 := mono L (fun j hj => col b L W h j hj)
  rw [times] at m1
  rw [times,← swap L L (second b)] at m2
  have hpair : ∀ i ∈ L, tot L (b.marks i) ≤
      2^93*(tot L (first b W i)+tot L (second b i)) := by
    intro i hi
    rw [← plus, ← times]
    apply mono
    intro j hj
    have ht := h.transfer i hi j hj
    have hh := h.hit i hi j hj
    unfold first second
    grind
  have result := mono L hpair
  rw [times,plus] at result
  grind

theorem allGroups (h : Good b L W) (medium same : I → R)
    (hm : ∀ i ∈ L, medium i ≤ 2^126*W*scale b i)
    (hs : ∀ i ∈ L, same i ≤ 2^205*W*b.g i*b.invU i)
    (series : tot L (scale b) ≤ 564) :
    tot L medium + tot L same + tot L (fun i => tot L (b.marks i)) ≤ 2^232*W := by
  have m1 := mono L hm
  rw [times] at m1
  have m2 : tot L same ≤ 2^205*W*tot L (scale b) := by
    rw [← times]
    apply mono
    intro i hi
    have g := h.pg i hi
    have pg : (0:R) ≤ b.g i := by grind
    have sq := OrderedRing.mul_le_mul_of_nonneg_left g pg
    have cu := OrderedRing.mul_le_mul_of_nonneg_left g (OrderedRing.mul_nonneg pg pg)
    have hp := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (show (0:R) ≤ 2^205 by grind) h.pW) (h.pU i hi)
    have m := OrderedRing.mul_le_mul_of_nonneg_left
      (show b.g i ≤ b.g i*b.g i*b.g i by grind) hp
    have hi' := hs i hi
    unfold scale
    grind
  have m3 := different b L W h
  have m4 := OrderedRing.mul_le_mul_of_nonneg_left series h.pW
  have hw := h.pW
  grind
#print axioms different
#print axioms allGroups
end Rounds
