module

public import Proof.SameChargeOverlap
public import Proof.RoundSampleLinks

@[expose] public section

noncomputable section
namespace SameCharge
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom VisitSplit Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

namespace Stage
variable (q : Stage u) {e c : Ends v p L} {l j : Active p L} {x y : ℝ}

open ShiftGeom.Steps (pre)

theorem multiplicity (s : Finset (Ends v p L)) :
    RoundSample.Multiplicity q (RoundSample.cells q s q.keys).family Event.row := by
  intro l w x F cover
  apply q.overlap s l w x F
  intro b hb
  obtain ⟨_,scale,row,e,me,c,mc,le',lc,lo,hi⟩ := cover b hb
  exact ⟨scale,row,e,c,⟨me,le'⟩,⟨mc,lc⟩,lo,hi⟩

end Stage
end SameCharge
