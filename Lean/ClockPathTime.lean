import ClockPathRow
import Mathlib.Topology.Order.Compact

noncomputable section
namespace ClockPath
open ShiftGeom ShiftGeom.Steps EdgePrefix RunInput GridGeom.Linear
variable {m n : ℕ} {L B : ℝ} {p : RealTree.Price m n}

theorem origin (S : Steps) : S.value (birth 0) = 0 := by
  apply Cross.zero
  intro i _
  rw [before (show birth 0 ≤ birth i by simp [birth,pre]), mul_zero]

theorem end_value (S : Steps) : S.value (pre S.n) = S.length := by
  refine le_antisymm (S.clock.upper _) (Cross.mono _ ?_)
  intro i hi
  have h : (i : ℝ)+1 ≤ S.n := by exact_mod_cast List.mem_range.mp hi
  rw [after (show stop i ≤ pre S.n by unfold stop pre; linarith), mul_one]

theorem elapsed (S : Steps) {i : ℕ} (hi : i < S.n) :
    S.value (birth (i+1)) = S.value (birth i) + S.len i := by
  have h := S.step_cost hi (x := birth i) (y := stop i) le_rfl
    (by unfold birth stop; linarith) le_rfl
  rw [show stop i - birth i = 1 by unfold stop birth; ring, mul_one] at h
  rw [← S.at_birth, show pre (i+1) = stop i by unfold stop pre; push_cast; ring]
  linarith only [h]

theorem span_diff {I : Type} (X : Fin n → I → ℝ) {s t : Fin (n+1)} (st : s ≤ t) (r : I) :
    atTime (fun k => X k r) t - atTime (fun k => X k r) s = RadiusGeom.span X s t r := by
  unfold atTime RadiusGeom.span
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc] at *
  split_ifs <;> first | omega | ring

theorem birth_mono : Monotone birth := by
  intro i j ij
  unfold birth pre
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ij) (by norm_num)) _

theorem birth_end (i : Fin n) : birth i.val ≤ pre n := by
  have e : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  unfold birth pre
  linarith

theorem has_time (r : Active p L) : 0 < n := by
  obtain ⟨k,_⟩ := (Finset.mem_filter.mp r.property).2
  exact Nat.zero_lt_of_lt k.isLt

namespace Allocation
variable {X : Fin n → Active p L → ℝ} (a : Allocation p L B X) (r : Active p L)

def offset (X : Fin n → Active p L → ℝ) (r : Active p L) := X ⟨0,has_time r⟩ r

/-- The missing term of the full-time convention is exactly the assigned
length (possibly positive) at the fictitious step zero. -/
theorem clock_at (t : Fin n) :
    (a.schedule r).value (birth t.val) + offset X r = atTime (fun k => X k r) t.succ := by
  obtain ⟨i,hi⟩ := t
  induction i with
  | zero =>
    rw [origin, zero_add, GridGeom.Linear.next]
    change offset X r = atTime (fun k => X k r) 0 + offset X r
    rw [GridGeom.Linear.first, zero_add]
  | succ i ih =>
    have hp : i < n := by omega
    rw [GridGeom.Linear.next, elapsed (a.schedule r) (show i < n from hp)]
    change _ + _ = atTime (fun k => X k r) (Fin.succ ⟨i,hp⟩) + X ⟨i+1,hi⟩ r
    rw [← ih hp]
    simp only [schedule, dite_eq_left hi]
    ring

theorem span {s t : Fin n} (st : s ≤ t) :
    (a.schedule r).value (birth t.val) - (a.schedule r).value (birth s.val) =
      RadiusGeom.span X s.succ t.succ r := by
  rw [← span_diff X (show s.succ ≤ t.succ from Fin.succ_le_succ_iff.mpr st) r,
    ← a.clock_at, ← a.clock_at]
  ring

theorem length_eq :
    (a.schedule r).length + offset X r = (∑ t, X t r) + 3*B := by
  let i : Fin n := ⟨n-1,by have := has_time r; omega⟩
  have eq : i.val+1 = n := by have := has_time r; dsimp [i]; omega
  have last : i.succ = Fin.last n := Fin.ext eq
  have h := a.clock_at r i
  rw [last, GridGeom.Linear.final] at h
  have step := elapsed (a.schedule r) i.isLt
  rw [eq, ← (a.schedule r).at_birth, show (a.schedule r).value (pre n) = _ from end_value (a.schedule r)] at step
  have cost : (a.schedule r).len i.val = 3*B := by
    simp only [schedule, dite_eq_right (not_lt.mpr eq.ge)]
  rw [cost] at step
  linarith only [h,step]

theorem total_length :
    (∑ r, (a.schedule r).length) ≤ RadiusGeom.withTails B X := by
  calc
    _ ≤ ∑ r, ((∑ t, X t r) + 3*B) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← a.length_eq i]
      exact le_add_of_nonneg_right (a.nonneg i _)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      unfold RadiusGeom.withTails RadiusGeom.total
      ring

theorem tail_room (t : Fin n) :
    (a.schedule r).value (birth t.val) + 3*B ≤ (a.schedule r).value (pre n) := by
  rw [show (a.schedule r).value (pre n) = _ from end_value (a.schedule r)]
  have h := GridGeom.Linear.mono (fun k => X k r) (a.nonneg r)
    (show t.succ ≤ Fin.last n from Fin.le_last _)
  rw [← a.clock_at, GridGeom.Linear.final] at h
  linarith only [h,a.length_eq r]

/-- Select the last point of the requested plateau, including zero steps. -/
theorem latest {x d : ℝ} (hx : x ≤ pre n) (hd : 0 ≤ d)
    (room : (a.schedule r).value x + d ≤ (a.schedule r).value (pre n)) :
    ∃ y, x ≤ y ∧ y ≤ pre n ∧ (a.schedule r).value y - (a.schedule r).value x = d ∧
      ∀ z, y < z → z ≤ pre n → d < (a.schedule r).value z - (a.schedule r).value x := by
  let f := (a.schedule r).value
  have hf : Continuous f := (a.schedule r).cont
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hx hf.continuousOn
    (show f x + d ∈ Set.Icc (f x) (f (pre n)) from ⟨le_add_of_nonneg_right hd, room⟩)
  have cp := isCompact_Icc (a := x) (b := pre n) |>.inter_right
    (isClosed_le hf (continuous_const (y := f x + d)))
  obtain ⟨y,⟨⟨xy,ye⟩,le⟩,last⟩ := cp.exists_isGreatest ⟨t,ht,eq.le⟩
  have ty := last (show t ∈ _ from ⟨ht,eq.le⟩)
  have ge : f t ≤ f y := (a.schedule r).clock.mono ty
  change f y ≤ f x + d at le
  refine ⟨y,xy,ye,show f y - f x = d by linarith only [eq,ge,le],?_⟩
  intro z yz ze
  have gt : f x + d < f z := lt_of_not_ge fun h =>
    yz.not_ge (last ⟨⟨xy.trans yz.le,ze⟩,h⟩)
  exact (show d < f z - f x by linarith only [gt])

theorem position (t : Fin n) {d : ℝ} (hd : 0 ≤ d) (cap : d ≤ 3*B) :
    ∃ y, birth t.val ≤ y ∧ y ≤ pre n ∧
      (a.schedule r).value y - (a.schedule r).value (birth t.val) = d ∧
      ∀ z, y < z → z ≤ pre n →
        d < (a.schedule r).value z - (a.schedule r).value (birth t.val) :=
  a.latest r (birth_end t) hd ((add_le_add le_rfl cap).trans (a.tail_room r t))

#print axioms clock_at
#print axioms span
#print axioms total_length
#print axioms position
end Allocation
end ClockPath
end


