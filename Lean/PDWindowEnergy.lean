import PDWindowGram

/-! Exact normalization and an elementary support bound for the squared
translation error. The extra length in this estimate will disappear by
subdivision of the translation. -/
noncomputable section
namespace PDWindow
open MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 2000000

theorem restrict_interval (g : ℝ → ℝ) (a b : ℝ) (ab : a ≤ b)
    (out : ∀ x, x ∉ Ioc a b → g x = 0) :
    (∫ x : ℝ, g x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le ab]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero out).symm

theorem mass : (∫ x : ℝ, tent x ^ 2) = denom := by
  have inside : Continuous (fun x => tent x ^ 2) := tent_cont.pow 2
  have out : ∀ x : ℝ, x ∉ Ioc (-640) 640 → tent x ^ 2 = 0 := by
    intro x hx
    have far : 640 ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
    rw [tent_zero far]; norm_num
  have left : (∫ x in (-640 : ℝ)..0, tent x ^ 2) = 640^3 / 3 := by
    calc
      _ = ∫ x in (-640 : ℝ)..0, (x+640)^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [uIcc_of_le (by norm_num : (-640 : ℝ) ≤ 0)] at hx
        have s : 0 ≤ 640 - |x| := by rw [abs_of_nonpos hx.2]; linarith [hx.1]
        rw [tent,max_eq_left s,abs_of_nonpos hx.2]; ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right (fun x => x^2) 640,integral_pow]
        norm_num
  have right : (∫ x in (0 : ℝ)..640, tent x ^ 2) = 640^3 / 3 := by
    calc
      _ = ∫ x in (0 : ℝ)..640, (640-x)^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 640)] at hx
        rw [tent,abs_of_nonneg hx.1,max_eq_left (sub_nonneg.mpr hx.2)]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun x => x^2) 640,integral_pow]
        norm_num
  rw [restrict_interval _ _ _ (by norm_num : (-640:ℝ) ≤ 640) out,
      ← intervalIntegral.integral_add_adjacent_intervals (inside.intervalIntegrable (-640) 0)
        (inside.intervalIntegrable 0 640),left,right]
  norm_num [denom]

theorem corr_zero : corr 0 = denom := by
  simpa only [corr,add_zero,sq] using mass

theorem norm : psi 0 = 1 := by rw [psi,corr_zero,div_self denom_pos.ne']

def energy (h : ℝ) := ∫ x : ℝ, (tr h x - tr 0 x)^2

theorem energy_nn (h : ℝ) : 0 ≤ energy h := integral_nonneg (fun _ => sq_nonneg _)

theorem energy_eq (h : ℝ) : energy h = 2 * (denom - corr h) := by
  have expn (x : ℝ) : (tr h x - tr 0 x)^2 =
      tr h x * tr h x + tr 0 x * tr 0 x - 2 * (tr h x * tr 0 x) := by ring
  unfold energy
  simp_rw [expn]
  have both : Integrable (fun x => tr h x * tr h x + tr 0 x * tr 0 x) :=
    (prod_int h h).add (prod_int 0 0)
  rw [integral_sub both ((prod_int h 0).const_mul 2),
      integral_add (prod_int h h) (prod_int 0 0),integral_const_mul,gram,gram,gram,
      sub_self,sub_self,sub_zero,corr_zero]
  ring

theorem energy_psi (h : ℝ) : energy h / denom = 2 * (1 - psi h) := by
  rw [energy_eq,psi]
  field_simp [denom_pos.ne']

theorem upper (t : ℝ) : psi t ≤ 1 := by
  have h := div_nonneg (energy_nn t) denom_pos.le
  rw [energy_psi] at h
  linarith

theorem lip (x h : ℝ) : |tr h x - tr 0 x| ≤ |h| := by
  unfold tr tent
  rw [add_zero]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le (x+h) x

theorem rough (h : ℝ) : energy h ≤ (1280 + 2*|h|)*h^2 := by
  let a := -640 - |h|
  let b := 640 + |h|
  have ab : a ≤ b := by unfold a b; linarith [abs_nonneg h]
  let g := fun x : ℝ => (tr h x - tr 0 x)^2
  have out (x : ℝ) (hx : x ∉ Ioc a b) : g x = 0 := by
    have far : 640 + |h| ≤ |x| := by
      by_contra! bad
      have k := abs_lt.mp bad
      exact hx ⟨by unfold a; linarith [k.1],k.2.le⟩
    have u : 640 ≤ |x| := by linarith only [far,abs_nonneg h]
    have v : 640 ≤ |x+h| := by
      have tri := abs_sub (x+h) h
      rw [add_sub_cancel_right] at tri
      linarith only [far,tri]
    simp only [g,tr,add_zero,tent_zero u,tent_zero v,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
  have c : Continuous g := ((tr_cont h).sub (tr_cont 0)).pow 2
  have sm (x : ℝ) : g x ≤ h^2 := by
    simpa only [g,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (lip x h) 2
  calc
    energy h = ∫ x in a..b, g x := restrict_interval g a b ab out
    _ ≤ ∫ _ in a..b, h^2 := intervalIntegral.integral_mono_on ab (c.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun x _ => sm x)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; unfold a b; ring

#print axioms mass
#print axioms norm
#print axioms energy_eq
#print axioms upper
#print axioms rough
end PDWindow
end
