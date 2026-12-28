module

public import Proof.MixOverlapCount
public import Proof.RoundSampleBatch
public import Proof.HitSliceTransfer

@[expose] public section

noncomputable section
namespace MixOverlap
open EdgePrefix EdgePrefix.RealTree GridGeom RunInput
open scoped Classical
set_option maxHeartbeats 1500000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {s : Finset (Ends v p L)} {j : ℕ}
  (q : SameCharge.Stage u)

/-- The early clock includes the assigned length of the fictitious step zero.
This is one common coordinate per physical row and time, independent of label. -/
def coordinate (l : Active p L) (t : ℝ) :=
  q.valAt l t + ClockPath.Allocation.offset q.X l

theorem monotone (l : Active p L) : Monotone (coordinate q l) :=
  fun _ _ st => add_le_add_left (q.mono l st) _

theorem linked {A : Ends v p L} {e : Event (Active p L)}
    (h : RoundSample.relation q.r s q.i j A e) :
    ∃ w ∈ (q.r.tables s j).visits, AltGrid.Linked (q.r.tables s j) w e ∧
      AltGrid.clockAt (q.r.tables s j) w w.birth = coordinate q e.row (ClockPath.start A) := by
  obtain ⟨pair,_,_,t,hv,_,li⟩ := h
  let w := (q.r.mark A).visit e.row t
  have early : w.early = q.i :=
    (AltGrid.mem_pair.mp li.pair_mem).2.symm.trans (AltGrid.mem_pair.mp pair).2
  refine ⟨w,hv,li,?_⟩
  rw [AltGrid.clockAt, early]
  exact (q.a.clock_at e.row A.1.val).symm

/-- The first user supplies a real linked visit; the second user puts
the common coordinate no later than the shared representative. -/
theorem supports (t : RoundSample.Family.Selection (RoundSample.off q.r s q.i j))
    (price : Event (Active p L) → MetricGeom.Ball n L)
    {e : Event (Active p L)} {x : ℝ}
    (h : (t.batch q Event.row price).span e x) :
    AltGrid.supports (q.r.tables s j) e (coordinate q e.row x) := by
  obtain ⟨A,ma,C,mc,ua,uc,lo,hi⟩ := h
  have la : RoundSample.relation q.r s q.i j A e := by
    change t.totalUse A = e at ua
    rw [← ua]
    exact (t.enters ma).2
  have lc : RoundSample.relation q.r s q.i j C e := by
    change t.totalUse C = e at uc
    rw [← uc]
    exact (t.enters mc).2
  obtain ⟨w,hw,lw,aw⟩ := linked q la
  obtain ⟨v',_,lv,cv⟩ := linked q lc
  exact ⟨w,hw,lw,aw.le.trans (monotone q e.row lo),
    (monotone q e.row hi).trans (cv.ge.trans lv.start)⟩

end MixOverlap
