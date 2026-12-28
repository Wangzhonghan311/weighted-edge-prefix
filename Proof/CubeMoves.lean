module

public import Proof.CubeBoundary
public import Proof.CubeBend

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom Matrix
open scoped Classical
set_option maxHeartbeats 2400000

def inc : D ≃ D := Equiv.addRight 1
def dec : D ≃ D := (Equiv.addRight 1).symm
def live (a : D) := a ≠ 0 ∧ a ≠ Fin.last 118

theorem inc_live (a : D) (h : live a) : val (inc a) = val a + 1 := by
  change (((a+1 : Fin 119).val:ℝ)-59) = _
  rw [Fin.val_add_one,ite_eq_right h.2,Nat.cast_add,Nat.cast_one,val]
  ring

theorem dec_live (a : D) (h : live a) : val (dec a) = val a - 1 := by
  have e : dec a = a - 1 := by simp [dec,sub_eq_add_neg]
  have p : 1 ≤ a.val := Nat.pos_of_ne_zero (fun e => h.1 (Fin.ext e))
  rw [e,val,Fin.val_sub_one_of_ne_zero h.1,Nat.cast_sub p,Nat.cast_one,val]
  ring

theorem tent_cost (a : D) (h : live a) :
    tent (inc a)*tent (dec a) = wt a - fee a := by
  unfold wt fee tent
  rw [inc_live a h,dec_live a h]
  split
  · next e =>
    rw [e]; norm_num [val, D]
  · next e =>
    rcases lt_or_gt_of_ne e with lt|gt
    · have ha : a.val ≤ 58 := Nat.le_of_lt_succ (show a.val < 59 from lt)
      have v : val a ≤ -1 := by
        have b : (a.val:ℝ) ≤ 58 := by exact_mod_cast ha
        unfold val; linarith
      rw [abs_of_nonpos (show val a + 1 ≤ 0 by linarith),
          abs_of_neg (show val a - 1 < 0 by linarith),abs_of_neg (show val a < 0 by linarith)]
      ring
    · have ha : 60 ≤ a.val := Nat.succ_le_of_lt (show 59 < a.val from gt)
      have v : 1 ≤ val a := by
        have b : 60 ≤ (a.val:ℝ) := by exact_mod_cast ha
        unfold val; linarith
      rw [abs_of_pos (show 0 < val a + 1 by linarith),
          abs_of_nonneg (show 0 ≤ val a - 1 by linarith),abs_of_pos (show 0 < val a by linarith)]
      ring

theorem dead (a : D) (h : ¬live a) : wt a = fee a := by
  unfold live at h
  push Not at h
  by_cases e : a = 0
  · rw [e]; norm_num [wt,tent,fee,val,D]
  · rw [h e]; norm_num [wt,tent,fee,val,D]

variable {k : ℕ}
def move (i : Fin k) (e : D ≃ D) : P k ≃ P k := Equiv.prodCongr (perm i e) (Equiv.refl _)
theorem move_dif (i : Fin k) (p : P k) (h : live (p.1 i)) :
    dif (move i inc p) = shift i (5/2) (dif p) ∧
    dif (move i dec p) = shift i (-(5/2)) (dif p) := by
  constructor <;> funext j <;> by_cases hj : j = i <;>
    simp [dif,move,pt,perm,act,shift,hj,inc_live _ h,dec_live _ h] <;> ring

theorem box_overlap (i : Fin k) (x : X k) (hx : live (x i)) :
    Real.sqrt (box (act i inc x)) * Real.sqrt (box (act i dec x)) = box x - edgeFee i x := by
  rw [box_at i,box_at i,box_at i,act_others,act_others]
  rw [Real.sqrt_mul (show 0 ≤ wt _ from sq_nonneg _),
    Real.sqrt_mul (show 0 ≤ wt _ from sq_nonneg _)]
  simp only [wt,Real.sqrt_sq (tent_pos _).le]
  have hi : tent ((act i inc x) i)*tent ((act i dec x) i) = wt (x i) - fee (x i) := by
    simpa only [act,ite_true] using tent_cost (x i) hx
  calc
    _ = (tent ((act i inc x) i)*tent ((act i dec x) i)) * (Real.sqrt (others i x))^2 := by ring
    _ = _ := by rw [hi,Real.sq_sqrt (others_nn i x)]; unfold edgeFee wt; ring

end Cube
