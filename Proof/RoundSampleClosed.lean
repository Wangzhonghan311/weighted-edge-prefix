module

public import Proof.RoundSampleGeom
public import Proof.SameCharge
public import Proof.VisitSplitSupport
public import Proof.MixOverlap

@[expose] public section

/-! Combine the two real grids on the one marked set and radius run.
The entire transfer on a retained subfamily uses the early clock.
Only the retention rate and the shared label book use the late round. -/
noncomputable section
namespace RoundSample
open GridGeom VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {s : Finset (Ends v p L)}
  {pick : Ends v p L → Ends v p L}

theorem offSupports (q : SameCharge.Stage u) (s : Finset (Ends v p L)) (j : ℕ) :
    Supports q (off q.r s q.i j) Event.row (offPrice q s j) :=
  ⟨off_fits q s j, off_anchors q s j, MixOverlap.multiplicity q s j⟩

theorem mixedClosed (r : VisitSplit.Plan u)
    (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    MixedGeometry r s ℕ := by
  apply mixed_geometric r sel
  intro i hi j _
  let q : SameCharge.Stage u := ⟨r,i,hi⟩
  exact ⟨offPrice q s j, restrict q _ _ _ (offSupports q s j)⟩

theorem geometryClosed : Geometry := by
  intro m n v p L u s f sel r
  exact ⟨Event (Active p L), ℕ, mixedClosed r sel, SameCharge.same_geometry r sel⟩

end RoundSample
end
