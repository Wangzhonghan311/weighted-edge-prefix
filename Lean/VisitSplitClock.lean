import VisitSplitPoint
import RoundSampleLinks

/-! Relate each actual late-round visit to the physical early path.
All three cumulative clock readings include exactly the same root offset. -/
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


def stopVisit (x : Ends v p L) (e : Label) (k : Fin n) :=
  (q.r.mark x).visit e.row k.succ

structure Travel (x : Ends v p L) (e : Label) (k : Fin n) : Prop where
  mem : stopVisit q x e k ∈ (Q).visits
  chosen : (Q).Chosen (stopVisit q x e k)
  linked : AltGrid.Linked Q (stopVisit q x e k) e
  before : start x ≤ Btime k.val
  after : Btime k.val ≤ atRep e
  finish : atRep e ≤ ShiftGeom.Steps.pre n
  born : q.valAt e.row (start x) + clock₀ e.row =
    AltGrid.clockAt Q (stopVisit q x e k) (birth x)
  arrived : q.valAt e.row (Btime k.val) + clock₀ e.row =
    AltGrid.clockAt Q (stopVisit q x e k) k.succ
  clock : q.valAt e.row (atRep e) + clock₀ e.row = AltGrid.position Q e

theorem travel (x : Ends v p L) (hx : x ∈ (F).marks) (e : Label) (he : (F).link x e) :
    ∃ k : Fin n, Travel q s j x e k := by
  have mx : x ∈ q.r.mixSet s q.i j := Finset.mem_toList.mp hx
  have ord := q.r.mix_order s mx
  have first := ((q.r.mix_iff s x q.i j).mp mx).2
  obtain ⟨mem,_,_,t,hv,ch,li⟩ := he
  have et := (AltGrid.mem_pair.mp mem).2
  have after : x.1.val.succ ≤ t := ch.future
  have pos : 0 < t.val := (Nat.succ_pos _).trans_le after
  obtain ⟨k,rfl⟩ : ∃ k : Fin n, k.succ = t := by
    exact ⟨⟨t.val-1,by omega⟩,Fin.ext (Nat.sub_add_cancel pos)⟩
  obtain ⟨d,a,loc,tm⟩ := q.r.instant_spec s j e ord.2 ord.1.le mem
  have kt : k.succ ≤ d := loc.follows (q.r.history s ord.2) hv li
  have dp : 0 < d.val := pos.trans_le kt
  have times := pointTime_range kt loc.lo loc.hi
  rw [← tm] at times
  refine ⟨k,hv,ch,li,ClockPath.birth_mono (Fin.succ_le_succ_iff.mp after),
    times.1,times.2,?_,?_,?_⟩
  · change (q.a.schedule e.row).value (Btime x.1.val.val) + clock₀ e.row =
      Linear.atTime (fun l => (q.r.tests (q.r.first x)).X l e.row) x.1.val.succ
    rw [first]
    exact q.a.clock_at e.row x.1.val
  · change (q.a.schedule e.row).value (Btime k.val) + clock₀ e.row =
      Linear.atTime (fun l => (q.r.tests (q.r.first x)).X l e.row) k.succ
    rw [first]
    exact q.a.clock_at e.row k
  · have equal := loc.early
    rw [et] at equal
    rw [tm]
    exact (point_clock q.a e.row dp loc.lo loc.hi).trans equal

theorem off_clock (x : Ends v p L) (hx : x ∈ (F).marks) (e : Label) (he : (F).link x e) :
    start x ≤ atRep e ∧ atRep e ≤ ShiftGeom.Steps.pre n ∧
    (q.a.schedule e.row).value (atRep e) + ClockPath.Allocation.offset (q.r.tests q.i).X e.row =
      AltGrid.position Q e := by
  obtain ⟨_,r⟩ := travel q s j x hx e he
  exact ⟨r.before.trans r.after,r.finish,r.clock⟩

theorem off_active (x : Ends v p L) (hx : x ∈ (F).marks) (e : Label) (he : (F).link x e)
    (t : ℝ) (lo : start x ≤ t) (hi : t ≤ atRep e) :
    AltGrid.supports Q e ((q.a.schedule e.row).value t +
      ClockPath.Allocation.offset (q.r.tests q.i).X e.row) := by
  obtain ⟨k,r⟩ := travel q s j x hx e he
  refine ⟨_,r.mem,r.linked,?_,?_⟩
  · change AltGrid.clockAt Q (stopVisit q x e k) (birth x) ≤ _
    rw [← r.born]
    exact add_le_add_left (q.mono _ lo) _
  · rw [← r.clock]
    exact add_le_add_left (q.mono _ hi) _

theorem off_delay (x : Ends v p L) (hx : x ∈ (F).marks) (e : Label) (he : (F).link x e) :
    q.valAt e.row (atRep e) - q.valAt e.row (start x) < q.h * (F).price e := by
  obtain ⟨k,r⟩ := travel q s j x hx e he
  have mx : x ∈ q.r.mixSet s q.i j := Finset.mem_toList.mp hx
  have ord := q.r.mix_order s mx
  have first := ((q.r.mix_iff s x q.i j).mp mx).2
  have rank : (Q).T (stopVisit q x e k).early = q.T := by
    change (q.r.tests (min (q.r.first x) j)).T = _
    rw [first,min_eq_left ord.1.le]; rfl
  have sc : (Q).B (stopVisit q x e k) = (F).price e :=
    (q.r.scales.dyadic x.1).trans he.2.2.1.symm
  have dist := r.linked.support
  rw [rank,sc,← r.clock] at dist
  change q.valAt e.row (atRep e) + clock₀ e.row -
    AltGrid.clockAt Q (stopVisit q x e k) (birth x) < q.h * (F).price e at dist
  rw [← r.born,add_sub_add_right_eq_sub] at dist
  exact dist

/-- Bound the remaining early-clock length starting at the actual
opposite-endpoint visit. The allowance includes the original edge gap. -/
theorem Travel.allowance {x : Ends v p L} {e : Label} {k : Fin n}
    (r : Travel q s j x e k) :
    64*sizeAt u x + 13 * distance (bounded u) (birth x) k.succ
        (endpoint u (opposite x)) e.row +
      (q.valAt e.row (atRep e) - q.valAt e.row (Btime k.val)) < 66*sizeAt u x := by
  have sc : (Q).B (stopVisit q x e k) = sizeAt u x := q.r.scales.dyadic x.1
  have a := r.linked.allowance
  rw [sc,← r.clock] at a
  change 64*sizeAt u x + 13 * distance (bounded u) (birth x) k.succ
        (endpoint u (opposite x)) e.row +
      (q.valAt e.row (atRep e) + clock₀ e.row -
        AltGrid.clockAt Q (stopVisit q x e k) k.succ) < 66*sizeAt u x at a
  rw [← r.arrived,add_sub_add_right_eq_sub] at a
  exact a

#print axioms travel
#print axioms off_clock
#print axioms off_active
#print axioms off_delay
#print axioms Travel.allowance
end VisitSplit
end
