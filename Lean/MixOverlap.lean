import MixOverlapAll

noncomputable section
namespace MixOverlap
open EdgePrefix EdgePrefix.RealTree GridGeom RunInput
open scoped Classical
set_option maxHeartbeats 1500000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {s : Finset (Ends v p L)} {j : ℕ}
  (q : SameCharge.Stage u)
  (t : RoundSample.Family.Selection (RoundSample.off q.r s q.i j))
  (price : Event (Active p L) → MetricGeom.Ball n L)

include t in
theorem order : q.i < j ∧ j ≤ q.r.last := by
  have h := t.fromMarks.subset (List.head_mem t.nonempty)
  exact q.r.mix_order s (e := t.marks.head t.nonempty) (Finset.mem_toList.mp h)

/-- Only actually used representatives count, once each. Both the price
assignment and the continuous support point are arbitrary. -/
theorem frequency_sharp (l : Active p L) (y x : ℝ) :
    let b := t.batch q Event.row price
    (CutGeom.tally b.labels (fun e => b.be e = y ∧ b.owner e = l ∧ b.span e x) : ℝ) ≤
      ((1 + ⌈4*q.h⌉₊ : ℕ) : ℝ) := by
  obtain ⟨ij,hj⟩ := order q t
  have rank : (q.r.tables s j).T q.i = q.T := by
    change (q.r.tests (min q.i j)).T = _
    rw [min_eq_left ij.le]
    rfl
  dsimp only
  have eq : (D ((q.r.tables s j).T q.i))^2 = q.h := by rw [rank]; rfl
  rw [← eq]
  apply sharp (q.r.history s hj) q.i l y (coordinate q l x) _ t.labelsOnce
  intro e he h
  obtain ⟨sc,row,sup⟩ := h
  change e.row = l at row
  have act := supports q t price sup
  rw [row] at act
  exact ⟨t.fromLabels.subset he,row,sc,act⟩

theorem frequency : (t.batch q Event.row price).Frequency := by
  intro l y x
  exact (frequency_sharp q t price l y x).trans
    (within_limit (HitSlice.largeH q.t2 rfl))

#print axioms order
#print axioms frequency_sharp
#print axioms frequency
end MixOverlap
