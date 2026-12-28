module

public import Proof.Combine
public import Proof.Height

@[expose] public section

open Lean.Grind Std Cross
namespace Rounds
set_option maxHeartbeats 1800000
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {I E A H S C : Type}

/-- Pre-integration evidence for one hit subfamily. Lost mark weight and
new copies must refer to this outcome, not to expected or pooled weights. -/
structure Pieces (C R : Type) where
  classes : List C
  split : C → Height.Slice R
  U : R
  r : R
  T : R
  mult : R
  F : R
  Q : R
  length : R

structure Slices (p : Pieces C R) (Z Y g inv W active : R) : Prop where
  params : Height.Params p.U p.r g p.T p.mult p.F p.Q
  reciprocal : inv * p.U = 1
  nonneg : 0 ≤ inv ∧ 0 ≤ Z ∧ 0 ≤ Y ∧ 0 ≤ p.length
  len : p.length ≤ 8*W*active
  valid : ∀ k ∈ p.classes, (p.split k).Valid p.U p.r p.length
  count : Height.countR p.classes ≤ 512*g
  source : ∃ t : Height.Initial R, ∃ k : t.Links p.split,
    t.mass = Z ∧ t.price = Y ∧
    t.Cuts k p.classes p.U p.length p.T p.mult p.F p.Q

theorem charge {p : Pieces C R} {Z Y g inv W active : R}
    (h : Slices p Z Y g inv W active) :
    Z ≤ 2^92*(8*g*inv*W*active + Y) := by
  obtain ⟨pi,pz,py,pl⟩ := h.nonneg
  obtain ⟨t,k,zt,yt,ht⟩ := h.source
  have hg := h.params.gpos
  have tr := t.transfer k h.params ht h.valid pl h.count h.reciprocal
  rw [zt,yt] at tr
  have ha := OrderedRing.mul_le_mul_of_nonneg_left h.len
    (OrderedRing.mul_nonneg (show 0 ≤ g by grind) pi)
  grind

theorem sampleFromSlices (b : Book I E A R) (i j : I) (W : R)
    (d : Draw S R) (p : S → Pieces C R)
    (pos : ∀ s ∈ d.samples, 0 ≤ d.prob s) (one : tot d.samples d.prob = 1)
    (caught : avg d d.z = b.caught i j)
    (hit : b.marks i j ≤ 2 * avg d d.z)
    (used : avg d d.y ≤ b.invU j*b.Y i j)
    (slices : ∀ s ∈ d.samples, Slices (p s) (d.z s) (d.y s) (b.g i)
         (b.invU i) W (b.slots i j)) :
    Sample d (b.marks i j) (b.caught i j) (b.invU j*b.Y i j) (first b W i j) :=
  ⟨pos,one,caught,hit,used,fun s hs => charge (slices s hs)⟩

end Rounds
