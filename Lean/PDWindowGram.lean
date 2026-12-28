import CubeBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The translates of the triangular pulse are real Gram vectors.
The measure is Lebesgue measure on the whole line. -/
noncomputable section
namespace PDWindow
open MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 2000000

def tent (x : ℝ) := max (640 - |x|) 0
def tr (t x : ℝ) := tent (x + t)
def corr (t : ℝ) := ∫ x : ℝ, tent (x+t) * tent x
def denom : ℝ := 2 * 640^3 / 3
def psi (t : ℝ) := corr t / denom

theorem denom_pos : 0 < denom := by norm_num [denom]

theorem tent_nn (x : ℝ) : 0 ≤ tent x := le_max_right _ _
theorem tent_zero {x : ℝ} (h : 640 ≤ |x|) : tent x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem tent_cont : Continuous tent :=
  (continuous_const.sub continuous_id.abs).max continuous_const

theorem tr_cont (t : ℝ) : Continuous (tr t) :=
  tent_cont.comp (continuous_id.add continuous_const)

theorem prod_int (a b : ℝ) : Integrable (fun x => tr a x * tr b x) := by
  apply ((tr_cont a).mul (tr_cont b)).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_Icc (a := -640-a) (b := 640-a)) ?_
  intro x hx
  have far : 640 ≤ |x + a| := by
    by_contra! bad
    obtain ⟨l,r⟩ := abs_lt.mp bad
    exact hx ⟨by linarith,by linarith⟩
  change tr a x * tr b x = 0
  simp only [tr,tent_zero far,zero_mul]

theorem shift (g : ℝ → ℝ) (a : ℝ) :
    (∫ x : ℝ, g (x+a)) = ∫ x : ℝ, g x := by
  have hm : MeasurableEmbedding (fun x => x + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  rw [← hm.integral_map,map_add_right_eq_self]

theorem gram (a b : ℝ) : (∫ x : ℝ, tr a x * tr b x) = corr (a-b) := by
  have h := shift (fun x => tent (x+(a-b)) * tent x) b
  simp only [show ∀ x : ℝ, x+b+(a-b) = x+a from fun x => by ring] at h
  exact h

theorem corr_even (t : ℝ) : corr (-t) = corr t := by
  have e := gram 0 t
  rw [zero_sub] at e
  rw [← e]
  simp only [tr,add_zero,corr,mul_comm]

theorem even (t : ℝ) : psi (-t) = psi t := by rw [psi,psi,corr_even]

theorem nonneg (t : ℝ) : 0 ≤ psi t :=
  div_nonneg (integral_nonneg (fun _ => mul_nonneg (tent_nn _) (tent_nn _))) denom_pos.le

theorem supp (t : ℝ) (ht : 1280 ≤ |t|) : psi t = 0 := by
  have vanish (x : ℝ) : tent (x+t) * tent x = 0 := by
    by_cases h : 640 ≤ |x|
    · rw [tent_zero h,mul_zero]
    have tri := abs_sub (x+t) x
    rw [add_sub_cancel_left] at tri
    rw [tent_zero (show 640 ≤ |x+t| by linarith),zero_mul]
  simp only [psi,corr,vanish,integral_zero,zero_div]

theorem quadratic {X : Type} [Fintype X] (z c : X → ℝ) :
    (∑ i, ∑ j, c i * (corr (z i - z j) * c j)) =
      ∫ x : ℝ, (∑ i, c i * tr (z i) x)^2 := by
  let F (i j : X) (x : ℝ) := c i * ((tr (z i) x * tr (z j) x) * c j)
  have int (i j : X) : Integrable (F i j) := ((prod_int _ _).mul_const _).const_mul _
  calc
    _ = ∑ i, ∑ j, ∫ x, F i j x := by
      simp only [F,integral_const_mul,integral_mul_const,gram]
    _ = ∫ x : ℝ, ∑ i, ∑ j, F i j x := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => int i j))]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => int i j)).symm
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro x
      dsimp only
      rw [sq,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by unfold F; ring

theorem psd {X : Type} [Fintype X] (z : X → ℝ) :
    (Matrix.of fun i j => psi (z i - z j)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.of_apply,star_trivial]
    rw [← neg_sub,even]
  intro c
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,star_trivial,Finset.mul_sum]
  have h : 0 ≤ (∑ i, ∑ j, c i * (corr (z i - z j) * c j)) / denom := by
    rw [quadratic]
    exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) denom_pos.le
  simp only [Finset.sum_div] at h
  convert h using 1
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by unfold psi; ring

#print axioms gram
#print axioms quadratic
#print axioms psd
#print axioms supp
end PDWindow
end
