import VisitSplitStamp
import ClockPathTime
import SameChargeTime

/-! Each merged event has a single representative physical position.
Use the last full depth of a plateau and include the shortening tail. -/
noncomputable section
namespace VisitSplit
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom
open scoped Classical
set_option maxHeartbeats 1400000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

section Unique
variable {H : Type} [Fintype H] {p' : Table n H} {z : Event H}
  {t t' : Fin (n+1)} {a a' : ℝ}

theorem Located.pos (loc : Located p' z t a) (h : p'.History) (hp : 0 < p'.top) :
    0 < nextCost (p'.L z.row) p'.top t := by
  by_cases hi : t.val < n
  · let i : Fin n := ⟨t.val,hi⟩
    have ti : t = i.castSucc := Fin.ext rfl
    have eq : nextCost (p'.L z.row) p'.top t = p'.L z.row i := by
      rw [nextCost,dite_eq_left hi]
    rw [eq]
    refine lt_of_le_of_ne (h.nonneg _ _) ?_
    intro zero
    have a1 := loc.adjusted
    rw [eq,← zero,zero_mul,add_zero] at a1
    have bad := loc.last i.succ (by rw [Linear.next,← zero,add_zero,← ti,a1])
    rw [ti] at bad
    exact Fin.castSucc_lt_succ.not_ge bad
  · rw [nextCost,dite_eq_right hi]
    positivity

theorem Located.before (loc : Located p' z t a) (h : p'.History) (hp : 0 < p'.top) :
    Linear.atTime (p'.L z.row) t ≤ p'.data.right z := by
  rw [← loc.adjusted]
  exact le_add_of_nonneg_right (mul_nonneg (loc.pos h hp).le loc.lo)

theorem Located.unique (loc : Located p' z t a) (h : p'.History) (hp : 0 < p'.top)
    (alt : Located p' z t' a') : t = t' ∧ a = a' := by
  have eq := le_antisymm (alt.last _ (loc.before h hp)) (loc.last _ (alt.before h hp))
  subst t'
  exact ⟨rfl,mul_left_cancel₀ (loc.pos h hp).ne'
    (add_left_cancel (loc.adjusted.trans alt.adjusted.symm))⟩
end Unique

/-- The virtual root has no moving interval. For actual users the
full time is positive by Located.follows and their real birth depth. -/
def pointTime (t : Fin (n+1)) (a : ℝ) := ShiftGeom.Steps.birth (t.val-1) + a

theorem pointTime_succ (i : Fin n) (a : ℝ) :
    pointTime i.succ a = ShiftGeom.Steps.birth i.val + a := by simp [pointTime]

section Physical
open ShiftGeom.Steps
variable {B : ℝ} {X : Fin n → Active p L → ℝ}
  (A : ClockPath.Allocation p L B X) (l : Active p L)
  {t : Fin (n+1)} {a : ℝ}

theorem pointTime_range {i : Fin n} (prior : i.succ ≤ t) (lo : 0 ≤ a) (hi : a ≤ 1) :
    ShiftGeom.Steps.birth i.val ≤ pointTime t a ∧ pointTime t a ≤ pre n := by
  induction t using Fin.cases with
  | zero => simp at prior
  | succ k =>
    rw [pointTime_succ]
    have b : (k.val : ℝ)+1 ≤ n := by exact_mod_cast k.isLt
    refine ⟨(ClockPath.birth_mono (Fin.succ_le_succ_iff.mp prior)).trans
      (le_add_of_nonneg_right lo),?_⟩
    unfold ShiftGeom.Steps.birth pre
    linarith only [b,hi]

theorem point_clock (ht : 0 < t.val) (lo : 0 ≤ a) (hi : a ≤ 1) :
    (A.schedule l).value (pointTime t a) + ClockPath.Allocation.offset X l =
      Linear.atTime (fun k => X k l) t + nextCost (fun k => X k l) B t * a := by
  induction t using Fin.cases with
  | zero => simp at ht
  | succ i =>
    rw [pointTime_succ,← A.clock_at l i]
    have c : nextCost (fun k => X k l) B i.succ = (A.schedule l).len i.val := by
      simp only [nextCost,Fin.val_succ,ClockPath.Allocation.schedule]
    rw [c]
    have step := (A.schedule l).step_cost (show i.val < (A.schedule l).n from i.isLt)
      (x := ShiftGeom.Steps.birth i.val) (y := ShiftGeom.Steps.birth i.val + a)
      le_rfl (le_add_of_nonneg_right lo) (by unfold ShiftGeom.Steps.birth stop; linarith)
    rw [add_sub_cancel_left] at step
    linarith only [step]
end Physical

namespace Plan
variable (r : Plan u) (s : Finset (Ends v p L)) (j : ℕ) (z : Event (Active p L))

def instant : ℝ :=
  if h : ∃ t a, Located (r.tables s j) z t a then
    pointTime h.choose h.choose_spec.choose
  else 0

theorem instant_eq (hj : j ≤ r.last) {t : Fin (n+1)} {a : ℝ}
    (loc : Located (r.tables s j) z t a) : r.instant s j z = pointTime t a := by
  have h : ∃ t a, Located (r.tables s j) z t a := ⟨t,a,loc⟩
  rw [instant,dite_eq_left h]
  obtain ⟨tEq,aEq⟩ := loc.unique (r.history s hj) r.scales.top h.choose_spec.choose_spec
  exact congrArg₂ pointTime tEq.symm aEq.symm

theorem instant_spec {i : ℕ} (hj : j ≤ r.last) (ij : i ≤ j)
    (mem : z ∈ AltGrid.pair (r.tables s j) i) :
    ∃ t a, Located (r.tables s j) z t a ∧ r.instant s j z = pointTime t a := by
  obtain ⟨hm,ie⟩ := AltGrid.mem_pair.mp mem
  obtain ⟨t,x,stamp⟩ := (r.merged s hj).1 _ hm
  obtain ⟨a,loc⟩ := locate (r.history s hj) r.scales.top
    (show z.early ≤ j from ie.le.trans ij) stamp
  exact ⟨t,a,loc,r.instant_eq s j z hj loc⟩
end Plan

/-- One function on labels. In particular no user or visit appears in
the choice of the terminal extension. -/
def offPrice (q : SameCharge.Stage u) (s : Finset (Ends v p L)) (j : ℕ)
    (e : Event (Active p L)) : MetricGeom.Ball n L :=
  q.a.label e.row (q.r.instant s j e)

#print axioms Located.unique
#print axioms point_clock
#print axioms Plan.instant_spec
#print axioms offPrice
end VisitSplit
end
