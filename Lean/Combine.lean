import Grid
import Series
open Lean.Grind Std Cross
set_option maxHeartbeats 2000000
namespace Rounds
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {I E A H S : Type}

/-- Finite sample outcomes. The first lower bound on hit weight and
the bound on used weight are expectations. No assumption of independence
between marks is used. -/
structure Draw (S R : Type) where
  samples : List S
  prob : S → R
  z : S → R
  y : S → R

def avg (d : Draw S R) (f : S → R) := tot d.samples (fun s => d.prob s * f s)
structure Sample (d : Draw S R) (Z caught label length : R) : Prop where
  pos : ∀ s ∈ d.samples, 0 ≤ d.prob s
  one : tot d.samples d.prob = 1
  expectation : avg d d.z = caught
  hit : Z ≤ 2 * avg d d.z
  used : avg d d.y ≤ label
  perOutcome : ∀ s ∈ d.samples, d.z s ≤ 2^92*(length+d.y s)

theorem sampling {d : Draw S R} {Z c y l : R} (h : Sample d Z c y l) :
    Z ≤ 2*c ∧ c ≤ 2^92*(l+y) := by
  have ht := h.hit
  have he := h.expectation
  constructor
  · rw [← he]; exact ht
  have byDraw : ∀ s ∈ d.samples,
      d.prob s * d.z s ≤ (2:R)^92 * (l*d.prob s + d.prob s*d.y s) := by
    intro s hs
    have := OrderedRing.mul_le_mul_of_nonneg_left (h.perOutcome s hs) (h.pos s hs)
    grind
  have hsum := mono d.samples byDraw
  rw [times,plus,times,h.one] at hsum
  have hy := h.used
  unfold avg at he hy
  grind

variable (b : Book I E A R) (L : List I) (W : R)
structure Evidence (layout : I → Grid.Layout E A H R) (d : I → I → Draw S R) : Prop where
  pW : 0 ≤ W
  pg : ∀ i ∈ L, 1 ≤ b.g i
  pU : ∀ i ∈ L, 0 ≤ b.invU i
  later : ∀ i ∈ L, tot L (b.slots i) ≤ b.g i
  samples : ∀ i ∈ L, ∀ j ∈ L, Sample (d i j) (b.marks i j) (b.caught i j)
       (b.invU j*b.Y i j) (first b W i j)
  packed : ∀ j ∈ L, tot L (fun i => b.Y i j) ≤ tot (b.events j) (b.labels j).b
  grid : ∀ j ∈ L, Grid.Input (b.labels j) (layout j) (b.events j) (b.atoms j) (b.g j)
  volume : ∀ j ∈ L, tot (b.atoms j) (b.labels j).budget ≤ 32*W*(128*b.g j)

theorem assembled {layout : I → Grid.Layout E A H R} {d : I → I → Draw S R}
    (ev : Evidence b L W layout d) (idx : I → Nat)
    (order : L.Pairwise (fun i j => idx i < idx j))
    (geom : ∀ i ∈ L, b.g i = (nr (idx i):R)+3)
    (size : ∀ i ∈ L, 2^(idx i)*b.invU i ≤ 3)
    (medium same : I → R)
    (hm : ∀ i ∈ L, medium i ≤ 2^126*W*scale b i)
    (hs : ∀ i ∈ L, same i ≤ 2^205*W*b.g i*b.invU i) :
    tot L medium + tot L same + tot L (fun i => tot L (b.marks i)) ≤ 2^232*W := by
  have facts : Good b L W := {
    pW := ev.pW
    pg := ev.pg
    pU := ev.pU
    later := ev.later
    hit := fun i hi j hj => (sampling (ev.samples i hi j hj)).1
    transfer := fun i hi j hj => (sampling (ev.samples i hi j hj)).2
    packed := ev.packed
    geometry := fun j hj => Grid.ledger _ _ (ev.grid j hj)
    volume := ev.volume }
  exact allGroups b L W facts medium same hm hs (finite564 b idx L order geom size)

/-- Final arithmetic only, conditional on the price-to-group decomposition. -/
theorem prices {J : Type} (groups : List J) (Z weight : J → R) (S M : R)
    (mass : 0 ≤ M) (budget : tot groups weight ≤ 256*M)
    (charges : ∀ j ∈ groups, Z j ≤ 2^232 * weight j)
    (marks : S ≤ 2^63*tot groups Z + 2^27*M) : S ≤ 2^320*M := by
  have h := mono groups charges
  rw [times] at h
  grind
#print axioms sampling
#print axioms assembled
#print axioms prices
end Rounds
