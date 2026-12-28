module

public import Proof.Imbalance
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
set_option maxHeartbeats 1500000
def height (a : ℝ) (k : ℕ) := a*2^k
def ramp (a : ℝ) (k : ℕ) (s : ℝ) :=
  2 * (min s (height a (k+1)) - min s (height a k))
def factor (a : ℝ) (k : ℕ) (s : ℝ) := ramp a k s / s

theorem height_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < height a k := by
  unfold height; positivity
theorem twice (a : ℝ) (k : ℕ) : height a (k+1) = 2 * height a k := by
  unfold height; rw [pow_succ]; ring

theorem ramp_eq {a : ℝ} (ha : 0 < a) (k : ℕ) (s : ℝ) :
    ramp a k s = height a (k+1) * min 1 (max 0 (2*s/height a (k+1) - 1)) := by
  have p := height_pos ha (k+1)
  have t := twice a k
  unfold ramp
  rw [mul_min_of_nonneg _ _ p.le,mul_max_of_nonneg _ _ p.le,mul_one,mul_zero,
      mul_sub (height a (k+1)),mul_div_cancel₀ _ p.ne',mul_one]
  simp only [min_def,max_def]; split_ifs <;> linarith

theorem ramp_mono {a : ℝ} (ha : 0 < a) (k : ℕ) {s t : ℝ} (le : s ≤ t) :
    ramp a k s ≤ ramp a k t := by
  have p := height_pos ha k
  unfold ramp
  rw [twice]
  simp only [min_def]; split_ifs <;> linarith

theorem ramp_zero {a : ℝ} (ha : 0 < a) (k : ℕ) : ramp a k 0 = 0 := by
  simp [ramp,min_eq_left (height_pos ha k).le,min_eq_left (height_pos ha (k+1)).le]

theorem factor_pos {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ factor a k s := by
  have h := ramp_mono ha k hs
  rw [ramp_zero ha] at h
  exact div_nonneg h hs

theorem factor_mul {a : ℝ} (ha : 0 < a) (k : ℕ) (s : ℝ) :
    factor a k s * s = ramp a k s := by
  by_cases z : s = 0
  · simp [z, ramp_zero ha]
  · exact div_mul_cancel₀ _ z

theorem sum_ramp (a : ℝ) (N : ℕ) (s : ℝ) :
    ∑ k ∈ Finset.range N, ramp a k s = 2*(min s (height a N)-min s a) := by
  unfold ramp
  rw [← Finset.mul_sum,collapse (fun k => min s (height a k))]
  simp [height]

theorem sum_factor {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (N : ℕ) :
    ∑ k ∈ Finset.range N, factor a k s ≤ 2 := by
  by_cases hz : s = 0
  · simp [factor,hz]
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hs (Ne.symm hz))
  rw [Finset.sum_mul]
  simp only [factor_mul ha, sum_ramp]
  linarith [min_le_left s (height a N), le_min hs ha.le]

theorem sum_change {a : ℝ} (ha : 0 < a) (N : ℕ) (s t : ℝ) :
    ∑ k ∈ Finset.range N, |ramp a k s - ramp a k t| ≤ 2*|s-t| := by
  have inc (x y : ℝ) (h : x ≤ y) :
      ∑ k ∈ Finset.range N, |ramp a k x - ramp a k y| ≤ 2*|x-y| := by
    simp only [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (ramp_mono ha _ h)),Finset.sum_neg_distrib,
      Finset.sum_sub_distrib,sum_ramp]
    have m := min_le_min_right a h
    simp only [min_def] at *
    split_ifs at * <;> linarith
  rcases le_total s t with h|h
  · exact inc s t h
  · simpa only [abs_sub_comm] using inc t s h
end EdgePrefix.RealTree
