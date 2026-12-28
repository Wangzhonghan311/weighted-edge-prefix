module

public import Proof.Same
public import Proof.Double

@[expose] public section

open Lean.Grind Std Cross
set_option maxHeartbeats 2000000
namespace Rounds
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {I E A H S C X M T J : Type}

-- One round, with multiplicity payments on physical rows and a
-- separate sample for the non-double-visit marks.
structure Diagonal (M T J X S C R : Type) where
  rs : List (Double.Row M T J X R)
  theta : R
  d : Draw S R
  p : S → Pieces C R
  U : R
  length : R
  heavy : R
  light : R

structure DiagOK (a : Diagonal M T J X S C R) (inv W g : R) : Prop where
  u : 1 ≤ a.U
  reciprocal : inv*a.U = 1
  theta : (2:R)^72*a.theta = 1
  cert : ∀ r ∈ a.rs, Double.Certified a.theta g r
  perturb : tot a.rs Double.Row.length ≤ 4*a.length
  len : a.length ≤ 8*W
  twice : a.U * a.heavy ≤ 2*tot a.rs Double.bill
  pos : ∀ s ∈ a.d.samples, 0 ≤ a.d.prob s
  one : tot a.d.samples a.d.prob = 1
  hit : a.light ≤ 5 * avg a.d a.d.z
  used : avg a.d a.d.y ≤ inv*(2^107*g*W)
  slices : ∀ s ∈ a.d.samples, Slices (a.p s) (a.d.z s) (a.d.y s) g inv W 1

theorem diagonal (a : Diagonal M T J X S C R) {inv W g : R}
    (pi : 0 ≤ inv) (pg : 0 ≤ g) (pw : 0 ≤ W) (h : DiagOK a inv W g) :
    a.heavy + a.light ≤ 2^205*W*g*inv :=
  sameRound a.d a.p a.U inv W g a.length _ _ _ h.u h.reciprocal pi pg pw
    h.len h.twice (Double.doubleBound a.rs h.theta pg h.cert h.perturb)
    h.pos h.one h.hit h.used h.slices

structure OffOK (b : Book I E A R) (i j : I) (W : R)
    (d : Draw S R) (p : S → Pieces C R) : Prop where
  pos : ∀ s ∈ d.samples, 0 ≤ d.prob s
  one : tot d.samples d.prob = 1
  caught : avg d d.z = b.caught i j
  hit : b.marks i j ≤ 2 * avg d d.z
  used : avg d d.y ≤ b.invU j*b.Y i j
  slices : ∀ s ∈ d.samples, Slices (p s) (d.z s) (d.y s) (b.g i)
         (b.invU i) W (b.slots i j)

/-- This is a conditional estimate for finite data. Construction of the
certificates from arbitrary real tree prices is a separate obligation. -/
theorem core (b : Book I E A R) (L : List I) (W : R)
    (a : I → Diagonal M T J X S C R) (f : I → Grid.Layout E A H R)
    (d : I → I → Draw S R) (p : I → I → S → Pieces C R)
    (pw : 0 ≤ W) (pg : ∀ i ∈ L, 1 ≤ b.g i) (pi : ∀ i ∈ L, 0 ≤ b.invU i)
    (later : ∀ i ∈ L, tot L (b.slots i) ≤ b.g i)
    (both : ∀ i ∈ L, DiagOK (a i) (b.invU i) W (b.g i))
    (mixed : ∀ i ∈ L, ∀ j ∈ L, OffOK b i j W (d i j) (p i j))
    (packed : ∀ j ∈ L, tot L (fun i => b.Y i j) ≤ tot (b.events j) (b.labels j).b)
    (grid : ∀ j ∈ L, Grid.Input (b.labels j) (f j) (b.events j) (b.atoms j) (b.g j))
    (volume : ∀ j ∈ L, tot (b.atoms j) (b.labels j).budget ≤ 32*W*(128*b.g j))
    (idx : I → Nat)
    (order : L.Pairwise (fun i j => idx i < idx j))
    (geom : ∀ i ∈ L, b.g i = (nr (idx i):R)+3)
    (size : ∀ i ∈ L, 2^(idx i)*b.invU i ≤ 3)
    (medium : I → R) (hm : ∀ i ∈ L, medium i ≤ 2^126*W*scale b i) :
    tot L medium + tot L (fun i => (a i).heavy+(a i).light)
       + tot L (fun i => tot L (b.marks i)) ≤ 2^232*W := by
  have ev : Evidence b L W f d := by
    refine ⟨pw,pg,pi,later,?_,packed,grid,volume⟩
    intro i hi j hj
    have t := mixed i hi j hj
    exact sampleFromSlices b i j W _ _ t.pos t.one t.caught t.hit t.used t.slices
  refine assembled b L W ev idx order geom size medium _ hm ?_
  intro i hi
  have gi := pg i hi
  exact diagonal (a i) (pi i hi) (by grind) pw (both i hi)
end Rounds
