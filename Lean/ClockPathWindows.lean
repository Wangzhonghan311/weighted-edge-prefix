import ClockPathRun

/-! Pointwise provenance for the simultaneous construction. Each physical
pair has a single oriented record. At least three quarters of the common
translations capture it. Every such cell admits the actual inward-rounded
window, strictly separated ticks and the RoundTrip used in Double. -/
noncomputable section
namespace ClockPath
open ShiftGeom ShiftGeom.Steps EdgePrefix EdgePrefix.RealTree RunInput MetricGeom
open scoped Classical
set_option maxHeartbeats 1200000
variable {m n T : ℕ} {L B : ℝ} {p : RealTree.Price m n} {v : Fin n → Edge m}
  {X : Fin n → Active p L → ℝ} {u : UnitGroup v p L}

def other (z : ShiftGeom.Mark (Ball n L)) := if z.right then z.first else z.second

def Named (u : UnitGroup v p L) (e : Ends v p L) (z : ShiftGeom.Mark (Ball n L)) :=
  z.k = expAt u e.1 ∧ z.birth = timeAt e ∧ z.pre = pre e.1.val.val ∧
    z.marked = ballAt u e ∧ other z = ballAt u (opposite e)

def cell (P : ShiftGeom.Path (Ball n L)) (F : Family) (z : ShiftGeom.Mark (Ball n L))
    (x : ℕ) (j : ℤ) :=
  Three (F.origin x) (F.width z.k) (z.t₀ P) (z.u₀ P) (z.v₀ P) j

def captured (P : ShiftGeom.Path (Ball n L)) (F : Family) (z : ShiftGeom.Mark (Ball n L)) :=
  F.xs.filter (fun x => decide (∃ j, cell P F z x j))

def RoundedCell (P : ShiftGeom.Path (Ball n L)) (F : Family) (z : ShiftGeom.Mark (Ball n L))
    (J x : ℕ) (j : ℤ) : Prop :=
  let a := edge (F.origin x) (F.width z.k) j - F.width z.k
  let d := F.width (z.k+J)
  let trip := z.rounded P a d
  let b := F.b z.k
  let view := P.view a d (2^J)
  Double.Window view (P.sample a d) b (b/2^84) trip (z.u₀ P) (z.v₀ P) ∧
    trip.lo < trip.hi ∧ Double.RoundTrip view b (6 * (b/2^84)) trip

theorem round_cell {P : ShiftGeom.Path (Ball n L)} {F : Family}
    {z : ShiftGeom.Mark (Ball n L)} {J x : ℕ} {j : ℤ} (h : VisitData P F z)
    (mesh : 2^84 * (16 * F.H) ≤ (2:ℝ)^J) (hc : cell P F z x j) :
    RoundedCell P F z J x j := by
  let a := edge (F.origin x) (F.width z.k) j - F.width z.k
  have endpt : z.v₀ P ≤ tick a (F.width (z.k+J)) (2^J) := by
    unfold tick a
    rw [F.refine_width]
    exact hc.2.2.2.trans_eq (sub_add_cancel _ _).symm
  have win := ShiftGeom.window h (F.width_pos _) (F.mesh z.k J mesh)
    (show a ≤ z.t₀ P from hc.1.1.le) endpt
  have samp := P.sampled a (F.width_pos (z.k+J)) (2^J)
  exact ⟨win,(Double.strictRound samp win).2,Double.rounded samp win⟩

namespace Allocation
variable (a : Allocation p L B X) (r : Active p L) (ht : 2 ≤ T) (e : Ends v p L)

def records (u : UnitGroup v p L) (ht : 2 ≤ T) (e : Ends v p L)
    (z : ShiftGeom.Mark (Ball n L)) : Prop :=
  Named u e z ∧ (a.schedule r).Witness (ShiftGeom.Prices.walk (a.path r)) (family u ht) z

/-- Conversely, the time-ordering process cannot introduce a new physical
pair. In particular only the later delay has to be checked on the board. -/
theorem records_iff :
    (∃ z, a.records r u ht e z) ↔ r ∈ a.twiceRows u e T := by
  rw [mem_twiceRows]
  constructor
  · rintro ⟨z,⟨ek,et,ep,em,eo⟩,hz⟩
    obtain ⟨i,ei,_,sl,bd⟩ := hz.index
    have ie : i = e.1.val.val := Nat.succ.inj (ei.symm.trans et)
    subst i
    rw [ek] at bd
    have lo : start e ≤ z.firstTime := sl
    have hi : z.secondTime ≤ pre n := hz.inside
    have d : a.delay e r z.secondTime ≤ H T * sizeAt u e := bd
    have d' : a.delay e r z.firstTime ≤ H T * sizeAt u e :=
      (sub_le_sub ((a.schedule r).clock.mono hz.order) le_rfl).trans d
    have f := hz.first
    have g := hz.second
    rw [ek,et] at f g
    unfold ShiftGeom.Mark.marked at em
    unfold other at eo
    cases side : z.right <;> simp only [side, Bool.false_eq_true, ite_false, ite_true] at em eo
    · rw [em] at f
      rw [eo] at g
      exact ⟨⟨_,lo,hz.order.trans hi,d',f⟩,⟨_,lo.trans hz.order,hi,d,g⟩⟩
    · rw [eo] at f
      rw [em] at g
      exact ⟨⟨_,lo.trans hz.order,hi,d,g⟩,⟨_,lo,hz.order.trans hi,d',f⟩⟩
  · rintro ⟨⟨x,xl,xr,xd,xe⟩,⟨y,yl,yr,yd,ye⟩⟩
    have k : expAt u e.1 ≤ (family u ht).K :=
      Finset.le_sup (f := expAt u) (Finset.mem_univ e.1)
    rcases le_total x y with xy | yx
    · obtain ⟨g,d,s⟩ := endpoints u e
      exact ⟨⟨expAt u e.1,pre e.1.val.val,x,y,timeAt e,ballAt u e,ballAt u (opposite e),false⟩,
        ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨k,⟨e.1.val.val,rfl,rfl,xl,yd⟩,xy,yr,xe,ye,g,d,s⟩⟩
    · obtain ⟨g,d,s⟩ := endpoints u (opposite e)
      rw [opposite_opposite] at g d s
      exact ⟨⟨expAt u e.1,pre e.1.val.val,y,x,timeAt e,ballAt u (opposite e),ballAt u e,true⟩,
        ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨k,⟨e.1.val.val,rfl,rfl,yl,xd⟩,yx,xr,ye,xe,g,d,s⟩⟩

theorem windows (mem : r ∈ a.twiceRows u e T) :
    let F := family u ht
    let P := (ShiftGeom.Prices.walk (a.path r)).path F
    ∃ z, a.records r u ht e z ∧
      3 * (F.xs.length:ℝ) ≤ 4 * ((captured P F z).length:ℝ) ∧
      ∀ x j, cell P F z x j → RoundedCell P F z (512 * GridGeom.G T) x j := by
  let F := family u ht
  let P := (ShiftGeom.Prices.walk (a.path r)).path F
  obtain ⟨z,name,ok⟩ := (a.records_iff r ht e).mpr mem
  obtain ⟨tu,uv⟩ := ok.data.order_time
  obtain ⟨i,_,ep,_,cost⟩ := ok.index
  have len : z.secondTime - z.pre ≤ pre (a.schedule r).n :=
    (sub_le_self _ (by rw [ep]; unfold pre; positivity)).trans ok.inside
  have paid : (a.schedule r).clock.s z.secondTime - (a.schedule r).clock.s z.pre ≤ F.H*F.b z.k := by
    change (a.schedule r).value z.secondTime - (a.schedule r).value z.pre ≤ _
    rw [ep,(a.schedule r).at_birth]
    exact cost
  have small : z.v₀ P - z.t₀ P ≤ F.quarter z.k :=
    F.short (a.schedule r).clock ok.scale len paid
  exact ⟨z,⟨name,ok⟩,F.three_quarters ok.scale tu uv small,
    fun _ _ h => round_cell ok.data (resolution u ht) h⟩

#print axioms records_iff
#print axioms windows
end Allocation
end ClockPath
end
