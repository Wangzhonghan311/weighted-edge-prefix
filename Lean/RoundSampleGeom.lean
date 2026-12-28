import RoundSampleSupport
import HitSliceStage

/-! For every nonempty deterministic selection, derive a complete
Batch.Input and call the actual first-hit and cutting proof. Numeric
conditions on the witness population are all discharged by the run. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 1800000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {E : Type} {s : Finset (Ends v p L)}
  {pick : Ends v p L → Ends v p L}
variable (q : SameCharge.Stage u) (a : Family (Ends v p L) E)
  (owner : E → Active p L) (price : E → MetricGeom.Ball n L)

theorem selected_input (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (early : ∀ x ∈ a.marks, Early q.r s q.i x)
    (scale : ∀ x ∈ a.marks, ∀ e, a.link x e → a.price e = sizeAt u x)
    (data : SelectedSupports q a owner price) (t : a.Selection) :
    (t.batch q owner price).Input q.T := by
  apply input q a owner price sel early scale data t
  · intro x hx
    obtain ⟨_,hm,hi⟩ := early x (t.fromMarks.subset hx)
    exact HitSlice.stage_num q (t.batch q owner price) rfl x hm hi
  · intro x hx
    obtain ⟨_,hm,hi⟩ := early x (t.fromMarks.subset hx)
    exact HitSlice.stage_pop q (t.batch q owner price) rfl x hm hi

theorem geometric (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (early : ∀ x ∈ a.marks, Early q.r s q.i x)
    (weight : a.weight = sizeAt u)
    (scale : ∀ x ∈ a.marks, ∀ e, a.link x e → a.price e = sizeAt u x)
    (data : SelectedSupports q a owner price) :
    a.Geometric ℕ (G q.T:ℝ) (1/(q.U:ℝ)) (RealTree.budget p L q.r.B) :=
  geometric_of_input q a owner price weight (selected_input q a owner price sel early scale data)

/-- Early witnesses and costs are taken from the early round, even
though the retention parameter in the mixed draw is the late U. -/
theorem off_geometric (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (j : ℕ) (z : Event (Active p L) → MetricGeom.Ball n L)
    (data : SelectedSupports q (off q.r s q.i j) Event.row z) :
    (off q.r s q.i j).Geometric ℕ ((book q.r s).g q.i) ((book q.r s).invU q.i)
      (RealTree.budget p L q.r.B) := by
  have h := geometric q (off q.r s q.i j) Event.row z sel
    (fun _ hx => off_early hx) rfl off_scale data
  have eg : (book q.r s).g q.i = (G q.T:ℝ) := congrArg Nat.cast (rank_eq q.r s q.i)
  have eu : (q.r.tables s q.i).U = q.U := by
    change (q.r.tests (min q.i q.i)).T / 2 = _
    rw [min_self]; rfl
  have ei : (book q.r s).invU q.i = 1/(q.U:ℝ) := by
    change 1/((q.r.tables s q.i).U:ℝ) = _
    rw [eu]
  rw [eg,ei]
  exact h

theorem light_geometric (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (k : Keys u E) (h : GridOK q s k) (z : E → MetricGeom.Ball n L)
    (data : SelectedSupports q (cells q s k).family k.row z) :
    LightGeometry q s k ℕ :=
  geometric q (cells q s k).family k.row z sel
    (fun _ hx => light_early hx) rfl (light_scale h) data

/-- Construct the entire mixed premise from per-grid, deterministic
input. Asking only about nonempty pairs avoids a fake last round. -/
theorem mixed_geometric (r : VisitSplit.Plan u)
    (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (data : ∀ i, ∀ hi : i ≤ r.last, ∀ j, (r.mixSet s i j).Nonempty →
      ∃ z, SelectedSupports (⟨r,i,hi⟩ : SameCharge.Stage u) (off r s i j) Event.row z) :
    MixedGeometry r s ℕ := by
  intro i j h
  obtain ⟨x,hx⟩ := h
  obtain ⟨ij,last⟩ := r.mix_order s hx
  have hi := ij.le.trans last
  obtain ⟨z,hz⟩ := data i hi j ⟨x,hx⟩
  exact off_geometric ⟨r,i,hi⟩ sel j z hz

#print axioms selected_input
#print axioms geometric
#print axioms off_geometric
#print axioms light_geometric
#print axioms mixed_geometric
end RoundSample
end
