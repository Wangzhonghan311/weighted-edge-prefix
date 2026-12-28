import RoundSampleLinks
import HitSliceTransfer

/-! Restricting grid estimates to a chosen subfamily. In particular the
closed span of actual users never extends beyond the latest representative.
Each label is counted once even when it has many users. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 1600000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {E : Type} {s : Finset (Ends v p L)}
  {pick : Ends v p L → Ends v p L}
variable (q : SameCharge.Stage u) (a : Family (Ends v p L) E)
  (owner : E → Active p L) (price : E → MetricGeom.Ball n L)

/-- Both potential users are needed. The later one bounds the test
time above by the stamp; the earlier one pays the delay from its birth. -/
theorem anchors_of_stamp (stamp : E → ℝ)
    (after : ∀ x ∈ a.marks, ∀ e, a.link x e → ClockPath.start x ≤ stamp e)
    (support : ∀ x ∈ a.marks, ∀ e, a.link x e → ∀ z : ℝ,
      ClockPath.start x ≤ z → z ≤ stamp e →
        MetricGeom.N (HitSlice.Batch.depth z) (q.z (owner e) z) (price e) ≤ q.h*a.price e) :
    Anchors q a owner price := by
  intro e _ c _ hc
  obtain ⟨x,hx,y,hy,ex,ey,lo,hi⟩ := hc
  have h := support x hx e ex _ lo (hi.trans (after y hy e ey))
  rw [HitSlice.Batch.depth_start] at h
  exact h

theorem batch_anchor (h : Anchors q a owner price) (t : a.Selection) :
    (t.batch q owner price).Anchor := by
  intro e he c hc hv
  exact h e (t.fromLabels.subset he) c (t.fromMarks.subset hc) (selected_span a t hv)

theorem batch_frequency (h : Multiplicity q a owner) (t : a.Selection) :
    (t.batch q owner price).Frequency := by
  intro l y z
  let b := t.batch q owner price
  let P (e : E) := b.be e = y ∧ b.owner e = l ∧ b.span e z
  change (CutGeom.tally t.labels P : ℝ) ≤ HitSlice.limit q.h
  rw [tally_set t.labels t.labelsOnce]
  apply h l y z
  intro e he
  have extract (Q : E → Prop) : e ∈ t.labels.toFinset.filter Q → e ∈ t.labels.toFinset ∧ Q e :=
    Finset.mem_filter.mp
  obtain ⟨mem,eq,row,sup⟩ := extract P he
  exact ⟨t.fromLabels.subset (List.mem_toFinset.mp mem),eq,row,selected_span a t sup⟩

/-- No cardinality claim is necessary from the geometry branch if it
already works directly with the sampled batches. -/
def SelectedSupports : Prop :=
  ∀ t : a.Selection, let b := t.batch q owner price
    b.Fit ∧ b.Anchor ∧ b.Frequency

theorem restrict (h : Supports q a owner price) :
    SelectedSupports q a owner price :=
  fun t => ⟨t.batch_fit q owner price h.fit,
    batch_anchor q a owner price h.anchor t,batch_frequency q a owner price h.overlap t⟩

theorem restrict_frequency (fit : Fits u a price) (anchors : Anchors q a owner price)
    (freq : ∀ t : a.Selection, (t.batch q owner price).Frequency) :
    SelectedSupports q a owner price :=
  fun t => ⟨t.batch_fit q owner price fit,batch_anchor q a owner price anchors t,freq t⟩

/-- Turn each true selected batch into the exact input to Lemma 7.
The two counts are properties of an early physical endpoint and its
allocation, independent of the retention experiment. -/
theorem input (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (sub : ∀ x ∈ a.marks, Early q.r s q.i x)
    (scale : ∀ x ∈ a.marks, ∀ e, a.link x e → a.price e = sizeAt u x)
    (data : SelectedSupports q a owner price)
    (t : a.Selection)
    (num : ∀ x ∈ t.marks,
      HitSlice.quota q.T ≤ Height.countR ((t.batch q owner price).witnesses x))
    (pop : ∀ x ∈ t.marks,
      Height.countR ((t.batch q owner price).nearby x) ≤ (q.T:ℝ)) :
    (t.batch q owner price).Input q.T := by
  obtain ⟨fit,anchor,overlap⟩ := data t
  exact ⟨q.t2,rfl,t.marksOnce,t.labelsOnce,fun x _ => q.r.scales.upper x.1,
    t.batch_sep q owner price sel (fun x hx => (sub x hx).1),
    t.batch_valid q owner price,t.batch_scale q owner price scale,
    t.batch_used q owner price,fit,anchor,overlap,num,pop⟩

/-- This is the exact payment expected by Family.Geometric. -/
theorem geometric_of_input (w : a.weight = sizeAt u)
    (h : ∀ t : a.Selection, (t.batch q owner price).Input q.T) :
    a.Geometric ℕ (G q.T:ℝ) (1/(q.U:ℝ)) (RealTree.budget p L q.r.B) := by
  intro t
  rw [w]
  exact (t.batch q owner price).slices (h t) (SameCharge.tails q.r q.valid)

#print axioms anchors_of_stamp
#print axioms batch_anchor
#print axioms batch_frequency
#print axioms restrict
#print axioms input
#print axioms geometric_of_input
end RoundSample
end

