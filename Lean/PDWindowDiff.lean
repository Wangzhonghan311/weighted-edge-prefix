import PDWindowEnergy

/-! Finite Gram tests for differences. No differentiation or Fourier
inversion is needed, and repetitions among the four points are allowed. -/
noncomputable section
namespace PDWindow
open MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 2000000

theorem symm (a b : ℝ) : psi (b-a) = psi (a-b) := by
  rw [← neg_sub,even]

theorem four (a b c d x y z w : ℝ) :
    0 ≤ x^2 + y^2 + z^2 + w^2 +
      2 * (x*y*psi (a-b) + x*z*psi (a-c) + x*w*psi (a-d) +
        y*z*psi (b-c) + y*w*psi (b-d) + z*w*psi (c-d)) := by
  have h := (psd ![a,b,c,d]).dotProduct_mulVec_nonneg ![x,y,z,w]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,norm] at h
  rw [symm a b,symm a c,symm a d,symm b c,symm b d,symm c d] at h
  linarith only [h]

theorem half (h : ℝ) : 1 - psi h ≤ 4 * (1 - psi (h/2)) := by
  have k := four h (h/2) 0 0 1 (-2) 1 0
  rw [show h-h/2 = h/2 by ring] at k
  simp only [sub_zero,sub_self,norm] at k
  linarith only [k]

theorem half_energy (h : ℝ) : energy h ≤ 4 * energy (h/2) := by
  apply (div_le_div_iff_of_pos_right denom_pos).mp
  rw [mul_div_assoc,energy_psi,energy_psi]
  linarith only [half h]

theorem first_diff (t h : ℝ) : (psi (t+h)-psi t)^2 ≤ 2 * (1 - psi h) := by
  have k := four (t+h) t 0 0 1 (-1) (psi t - psi (t+h)) 0
  simp only [add_sub_cancel_left,sub_zero,sub_self,norm] at k
  linarith only [k]

theorem second_diff (t h : ℝ) : 2 * psi t - psi (t+h) - psi (t-h) ≤ 2 * (1 - psi h) := by
  have k := four (t+h) t h 0 1 (-1) (-1) 1
  simp only [add_sub_cancel_left,add_sub_cancel_right,sub_zero] at k
  linarith only [k]

theorem product_diff (t h : ℝ) :
    psi t ^ 2 - psi (t+h) * psi (t-h) ≤ 4 * (1 - psi h) := by
  have a := first_diff t h
  have b := first_diff t (-h)
  rw [even,← sub_eq_add_neg] at b
  have c := mul_le_mul_of_nonneg_left (second_diff t h) (nonneg t)
  have d := mul_le_mul_of_nonneg_right (upper t) (sub_nonneg.mpr (upper h))
  have e := sq_nonneg ((psi (t+h) - psi t) + (psi (t-h) - psi t))
  linarith only [a,b,c,d,e]

#print axioms four
#print axioms half_energy
#print axioms first_diff
#print axioms second_diff
#print axioms product_diff
end PDWindow
end
