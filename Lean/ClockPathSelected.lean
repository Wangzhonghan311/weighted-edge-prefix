import ClockPathSupport
import RoundSampleSupport
import HitSliceStage

/-! Actual users inherit the same physical-time bounds. This connects
the geometry to the sampler without assuming its separate total-price
estimate. No replacement price or alternative assignment is introduced. -/
noncomputable section
namespace SameCharge.Stage
open EdgePrefix EdgePrefix.RealTree RunInput MetricGeom RoundSample
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} (q : Stage u) {s : Finset (Ends v p L)}
  {pick : Ends v p L → Ends v p L} {e : Ends v p L} {b : Label p L} {x : ℝ}

/-- Even the possibly longer interval through the chosen representative
is controlled. This includes the part after the last use of a label. -/
theorem linked_precision (h : q.linked s e b) (lo : ClockPath.start e ≤ x)
    (hi : x ≤ q.stamp b) :
    N (HitSlice.Batch.depth x) (q.z b.row x) (q.terminalPrice b) ≤ q.d * q.price b := by
  obtain ⟨_,last,delay,_⟩ := q.linked_delay h
  exact (q.a.label_motion b.row hi last).trans
    ((sub_le_sub le_rfl (q.mono b.row lo)).trans delay)

variable (k : (RoundSample.cells q s q.keys).family.Selection)

theorem chosen_price (he : e ∈ k.marks) :
    let z := k.totalUse e
    z ∈ k.labels ∧ z.row ∈ q.doneRows e ∧ q.key e z.row = z ∧
      q.price z = sizeAt u e ∧
      N (timeAt e) (ballAt u e) (q.terminalPrice z) ≤ 65 * sizeAt u e ∧
      ClockPath.start e ≤ q.stamp z ∧ q.stamp z ≤ ShiftGeom.Steps.pre n ∧
      q.a.delay e z.row (q.stamp z) ≤ q.h * sizeAt u e := by
  have hm : e ∈ RoundSample.light q s := Finset.mem_toList.mp (k.fromMarks.subset he)
  obtain ⟨inList,link⟩ := k.enters he
  obtain ⟨_,row,key,scale,_,fit⟩ := q.link_info hm link
  obtain ⟨after,last,_,delay⟩ := q.link_delay hm link
  rw [scale] at delay
  exact ⟨inList,row,key,scale,fit,after,last,delay⟩

theorem chosen_precision
    (h : (k.batch q GridGeom.Event.row q.terminalPrice).span b x) :
    N (HitSlice.Batch.depth x) (q.z b.row x) (q.terminalPrice b) ≤ q.h * q.price b :=
  q.cover_precision (RoundSample.selected_span _ k h)

/-- Specialize the existing selection and witness theorems to the actual
same-round keys. In particular, the scale comes directly from the physical
incidence, independently of a bound for the full grid. -/
theorem chosen_input (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    (k.batch q GridGeom.Event.row q.terminalPrice).Input q.T := by
  let a := (RoundSample.cells q s q.keys).family
  let g := k.batch q GridGeom.Event.row q.terminalPrice
  have early : ∀ y ∈ a.marks, RoundSample.Early q.r s q.i y :=
    fun _ h => RoundSample.light_early h
  have scale : ∀ y ∈ a.marks, ∀ z, a.link y z → a.price z = sizeAt u y :=
    fun _ h _ link => (q.link_info (s := s) (Finset.mem_toList.mp h) link).2.2.2.1
  have supports := RoundSample.restrict q a GridGeom.Event.row q.terminalPrice (q.light_supports s)
  apply RoundSample.input q a GridGeom.Event.row q.terminalPrice sel early scale supports k
  · intro y h
    have t := early y (k.fromMarks.subset h)
    exact HitSlice.stage_num q g rfl y t.2.1 t.2.2
  · intro y h
    have t := early y (k.fromMarks.subset h)
    exact HitSlice.stage_pop q g rfl y t.2.1 t.2.2

theorem clock_light_geometry (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    RoundSample.LightGeometry q s q.keys ℕ :=
  RoundSample.geometric_of_input q (RoundSample.cells q s q.keys).family
    GridGeom.Event.row q.terminalPrice rfl (fun t => q.chosen_input t sel)

#print axioms linked_precision
#print axioms chosen_price
#print axioms chosen_precision
#print axioms chosen_input
#print axioms clock_light_geometry
end SameCharge.Stage
end

