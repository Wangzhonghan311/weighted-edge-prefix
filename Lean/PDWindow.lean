import CubeBase
import PDWindowDiff

/-! A compactly supported, normalized positive definite window.
The bounds before weakening to the Cube interface are 12 and 24. -/
noncomputable section
namespace PDWindow
open MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 2000000

theorem refined (n : ℕ) (h : ℝ) :
    energy h ≤ 1280*h^2 + 2 * |h| * h^2 / (2:ℝ)^n := by
  induction n generalizing h with
  | zero =>
    rw [pow_zero,div_one]
    linarith only [rough h]
  | succ n ih =>
    have prev := ih (h/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at prev
    refine (half_energy h).trans ((mul_le_mul_of_nonneg_left prev (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
    rw [pow_succ]
    ring

/-- Sending the mesh of the translation subdivision to zero removes
the extra two end strips. This argument also includes h = 0. -/
theorem energy_bound (h : ℝ) : energy h ≤ 1280*h^2 := by
  by_contra! bad
  have pos := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    (2 * |h| * h^2 / (energy h - 1280*h^2)) (by norm_num : (1:ℝ) < 2)
  have small : 2 * |h| * h^2 / (2:ℝ)^n < energy h - 1280*h^2 := by
    rw [div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n),mul_comm (energy h - 1280*h^2)]
    exact (div_lt_iff₀ pos).mp hn
  linarith only [refined n h,small]

theorem deficit (h : ℝ) : 2 * (1 - psi h) ≤ 12*h^2 / 1280^2 := by
  rw [← energy_psi]
  apply (div_le_div_of_nonneg_right (energy_bound h) denom_pos.le).trans_eq
  unfold denom
  ring

theorem loss12 (t : ℝ) : 1 - psi t ^ 2 ≤ 12*t^2 / 1280^2 := by
  linarith only [deficit t,sq_nonneg (1-psi t)]

theorem bend24 (t h : ℝ) :
    psi t ^ 2 - psi (t+h)*psi (t-h) ≤ 24*h^2 / 1280^2 := by
  linarith only [product_diff t h,deficit h]

theorem loss (t : ℝ) : 1 - psi t ^ 2 ≤ 14*t^2 / 1280^2 := by
  linarith only [loss12 t,sq_nonneg t]

theorem bend (t h : ℝ) :
    psi t ^ 2 - psi (t+h)*psi (t-h) ≤ 90*h^2 / 1280^2 := by
  linarith only [bend24 t h,sq_nonneg h]

def window : Cube.Window where
  f := psi
  norm := norm
  even := even
  nonneg := nonneg
  upper := upper
  supp := supp
  loss := loss
  bend := bend
  psd := psd

theorem window_exists : Nonempty Cube.Window := ⟨window⟩
theorem exists_window : Nonempty Cube.Window := window_exists

theorem strong_window :
    ∃ w : Cube.Window, (∀ t, 1 - w.f t ^ 2 ≤ 12*t^2 / 1280^2) ∧
      ∀ t h, w.f t ^ 2 - w.f (t+h)*w.f (t-h) ≤ 24*h^2 / 1280^2 :=
  ⟨window,loss12,bend24⟩

#print axioms energy_bound
#print axioms deficit
#print axioms loss12
#print axioms bend24
#print axioms window
#print axioms strong_window
#print axioms window_exists
#print axioms exists_window
end PDWindow
end
