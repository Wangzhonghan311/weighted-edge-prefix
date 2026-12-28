import VisitSplitClock
import RoundSampleSupport

/-! A price is attached to an event, not to its users. The support bound
holds on the whole real interval from each user to that common event. -/
noncomputable section
namespace VisitSplit
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom
open scoped Classical
set_option maxHeartbeats 1400000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}
variable (q : SameCharge.Stage u) (s : Finset (Ends v p L)) (j : ℕ)
local notation "F" => RoundSample.off q.r s q.i j
local notation "Q" => q.r.tables s j
local notation "Label" => Event (Active p L)

local notation "clock₀" => ClockPath.Allocation.offset q.X
local notation "atRep" => q.r.instant s j
local notation "Btime" => ShiftGeom.Steps.birth
local notation "start" => ClockPath.start

open HitSlice.Batch
open MetricGeom (N)

/-- The terminal extension of the price at y gives the true projection
at any depth already visible at t, including points inside a step. -/
theorem motion_to_price {B : ℝ} {X : Fin n → Active p L → ℝ}
    (a : ClockPath.Allocation p L B X) (l : Active p L)
    {t y : ℝ} (ty : t ≤ y) (last : y ≤ ShiftGeom.Steps.pre n) :
    N (depth t) ((a.path l).z t) (a.label l y) ≤
      (a.schedule l).value y - (a.schedule l).value t := by
  have visible (v : ℝ) (tv : t ≤ v) (vy : v ≤ y) :
      depth t ≤ (a.schedule l).depth v := by
    rw [ShiftGeom.Steps.depth,show (a.schedule l).n = n from rfl,
      ite_eq_right (not_lt.mpr (vy.trans last))]
    exact depth_mono tv
  unfold N
  rw [a.label_at l (visible y ty le_rfl)]
  exact (ShiftGeom.Prices.walk (a.path l)).motion (depth t) t y ty visible

theorem off_support (x : Ends v p L) (hx : x ∈ (F).marks) (e : Label) (he : (F).link x e)
    (t : ℝ) (lo : start x ≤ t) (hi : t ≤ atRep e) :
    N (depth t) ((q.a.path e.row).z t) (offPrice q s j e) ≤ q.h * (F).price e := by
  have last := (off_clock q s j x hx e he).2.1
  apply (motion_to_price q.a e.row hi last).trans
  exact (sub_le_sub_left (q.mono e.row lo) (q.valAt e.row (atRep e))).trans
    (off_delay q s j x hx e he).le

/-- The original y visit is at layer k, whereas the label is evaluated
at the actual later representative. Its price is projected to x's birth. -/
theorem off_fit_strict (x : Ends v p L) (hx : x ∈ (F).marks) (e : Label) (he : (F).link x e) :
    N (timeAt x) (ballAt u x) (offPrice q s j e) < 66*sizeAt u x := by
  obtain ⟨k,r⟩ := travel q s j x hx e he
  let y := ballAt u (opposite x)
  let z := (q.a.path e.row).z (Btime k.val)
  let d := distance (bounded u) (birth x) k.succ (endpoint u (opposite x)) e.row
  have before : timeAt x ≤ depth (Btime k.val) := by
    rw [← depth_start x]
    exact depth_mono r.before
  have near : N (timeAt x) y z ≤ 5*d := by
    have b := MetricGeom.D_lower u.1 (timeAt (opposite x)) y z
    unfold y z at b
    rw [q.a.distance_at_layer u (opposite x) e.row k] at b
    exact b
  have nd : 0 ≤ d := (RunInput.motion (bounded u) u.1 q.r.scales.top.le).dist
    (birth x) k.succ r.chosen.future (endpoint u (opposite x)) e.row
  have jump : N (timeAt x) z (offPrice q s j e) ≤
      q.valAt e.row (atRep e) - q.valAt e.row (Btime k.val) :=
    (MetricGeom.N_mono before _ _).trans (motion_to_price q.a e.row r.after r.finish)
  have gap : N (timeAt x) (ballAt u x) y ≤ 64*sizeAt u x := SameCharge.gap64 u x
  have allow : 64*sizeAt u x + 13*d +
      (q.valAt e.row (atRep e) - q.valAt e.row (Btime k.val)) < 66*sizeAt u x :=
    Travel.allowance q s j r
  apply lt_of_le_of_lt (HitSlice.tri _ _ y _)
  apply lt_of_le_of_lt (add_le_add gap (HitSlice.tri _ y z _))
  linarith only [near,nd,jump,allow]

theorem off_fit (x : Ends v p L) (hx : x ∈ (F).marks) (e : Label) (he : (F).link x e) :
    N (timeAt x) (ballAt u x) (offPrice q s j e) ≤ 66*sizeAt u x :=
  (off_fit_strict q s j x hx e he).le

theorem off_fits : RoundSample.Fits u F (offPrice q s j) :=
  off_fit q s j

theorem off_covered (e : Label) (t : ℝ) (ht : (F).covers e t) :
    N (depth t) (q.z e.row t) (offPrice q s j e) ≤ q.h * (F).price e := by
  obtain ⟨x,hx,y,hy,ex,ey,lo,hi⟩ := ht
  exact off_support q s j x hx e ex t lo (hi.trans (off_clock q s j y hy e ey).1)

theorem off_anchors : RoundSample.Anchors q F Event.row (offPrice q s j) :=
  RoundSample.anchors_of_stamp q F Event.row (offPrice q s j) (q.r.instant s j)
    (fun x hx e he => (off_clock q s j x hx e he).1) (off_support q s j)

/-- Both predicates required by the actual batch, for each exact choice
of users and labels. The independent frequency estimate is not used. -/
theorem batch_geometry (t : (F).Selection) :
    let b := t.batch q Event.row (offPrice q s j)
    b.Fit ∧ b.Anchor :=
  ⟨t.batch_fit q Event.row (offPrice q s j) (off_fits q s j),
    RoundSample.batch_anchor q F Event.row (offPrice q s j) (off_anchors q s j) t⟩

#print axioms motion_to_price
#print axioms off_fit_strict
#print axioms off_fits
#print axioms off_support
#print axioms off_covered
#print axioms off_anchors
#print axioms batch_geometry
end VisitSplit
end
