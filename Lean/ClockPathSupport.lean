import ClockPathLight
import RoundSampleLinks
import SameChargeOverlap

/-! On the entire closed hull of potential users, the supporting price
projects within D b (and hence H b) at the current physical depth.
The same bounds survive arbitrary subsampling and ties at the endpoints. -/
noncomputable section
open EdgePrefix EdgePrefix.RealTree RunInput MetricGeom
open scoped Classical
set_option maxHeartbeats 1100000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

namespace ClockPath.Allocation
variable {B : ℝ} {X : Fin n → Active p L → ℝ} (a : Allocation p L B X)
  (l : Active p L) {x y : ℝ}

/-- No jump to the new depth may change its older projections.
Only positions inside the row, up to and including its tail, are used. -/
theorem label_motion (xy : x ≤ y) (last : y ≤ ShiftGeom.Steps.pre n) :
    N (HitSlice.Batch.depth x) ((a.path l).z x) (a.label l y) ≤
      (a.schedule l).value y - (a.schedule l).value x := by
  have deep (t : ℝ) (lo : x ≤ t) (hi : t ≤ y) :
      HitSlice.Batch.depth x ≤ (a.schedule l).depth t := by
    rw [ShiftGeom.Steps.depth, show (a.schedule l).n = n from rfl,
      ite_eq_right (not_lt.mpr (hi.trans last))]
    exact HitSlice.Batch.depth_mono lo
  unfold N
  rw [a.label_at l (deep y xy le_rfl)]
  exact (ShiftGeom.Prices.walk (a.path l)).motion _ _ _ xy deep

end ClockPath.Allocation

namespace SameCharge.Stage
open RoundSample
variable (q : Stage u) {s : Finset (Ends v p L)} {b : Label p L}
  {e : Ends v p L} {t : ℝ}

theorem linked_delay (h : q.linked s e b) :
    ClockPath.start e ≤ q.stamp b ∧ q.stamp b ≤ ShiftGeom.Steps.pre n ∧
    q.lag e b.row (q.stamp b) ≤ q.d * q.price b ∧
    q.a.delay e b.row (q.stamp b) ≤ q.h * q.price b :=
  q.link_delay (Finset.mem_toList.mp h.1) h.2

/-- The earlier user bounds the entire cost. The later user ensures
that the same representative is still ahead in chronological time. -/
theorem cover_delay (h : (cells q s q.keys).family.covers b t) :
    t ≤ q.stamp b ∧ q.stamp b ≤ ShiftGeom.Steps.pre n ∧
    q.valAt b.row (q.stamp b) - q.valAt b.row t ≤ q.d * q.price b := by
  obtain ⟨x,mx,y,my,lx,ly,xt,ty⟩ := h
  obtain ⟨_,last,delay,_⟩ := q.linked_delay (s := s) ⟨mx,lx⟩
  have later := (q.linked_delay (s := s) ⟨my,ly⟩).1
  exact ⟨ty.trans later,last,(sub_le_sub le_rfl (q.mono b.row xt)).trans delay⟩

theorem cover_strong (h : (cells q s q.keys).family.covers b t) :
    N (HitSlice.Batch.depth t) (q.z b.row t) (q.terminalPrice b) ≤ q.d * q.price b := by
  obtain ⟨time,last,bound⟩ := q.cover_delay h
  exact (q.a.label_motion b.row time last).trans bound

theorem cover_precision (h : (cells q s q.keys).family.covers b t) :
    N (HitSlice.Batch.depth t) (q.z b.row t) (q.terminalPrice b) ≤ q.h * q.price b :=
  (q.cover_strong h).trans (mul_le_mul_of_nonneg_right q.dh (GridGeom.dy_pos q.r.scales.pos _).le)

theorem light_fits (s : Finset (Ends v p L)) :
    Fits u (cells q s q.keys).family q.terminalPrice :=
  fun _ me _ link => q.link_fit (Finset.mem_toList.mp me) link

theorem light_anchors (s : Finset (Ends v p L)) :
    Anchors q (cells q s q.keys).family GridGeom.Event.row q.terminalPrice := by
  intro b _ c _ cover
  have h := q.cover_precision cover
  rw [HitSlice.Batch.depth_start] at h
  exact h

/-- Reuse the independent SameCharge multiplicity estimate unchanged. -/
theorem light_supports (s : Finset (Ends v p L)) :
    Supports q (cells q s q.keys).family GridGeom.Event.row q.terminalPrice := by
  refine ⟨q.light_fits s,q.light_anchors s,?_⟩
  intro l w t F cover
  apply q.overlap s l w t F
  intro b hb
  obtain ⟨_,price,row,x,mx,y,my,lx,ly,xt,ty⟩ := cover b hb
  exact ⟨price,row,x,y,⟨mx,lx⟩,⟨my,ly⟩,xt,ty⟩

#print axioms ClockPath.Allocation.label_motion
#print axioms linked_delay
#print axioms cover_precision
#print axioms light_fits
#print axioms light_anchors
#print axioms light_supports
end SameCharge.Stage
end
