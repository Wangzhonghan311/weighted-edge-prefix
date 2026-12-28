import Dyadic
noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ}

def normPrice (a : ℝ) (k : ℕ) (p : Price m n) : Price m n :=
  fun e => 8 * factor a k (row p e.2 e.1.1.1.val) * p e

theorem project_norm (a : ℝ) (k : ℕ) (p : Price m n) (c : Child n) (i : Fin m) :
    project (normPrice a k p) (c,i) =
    8 * factor a k (row p i (c.1.1.val+1)) * project p (c,i) := by
  unfold project
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : parent j.1 = some c
  · have h := predecessor (c:=j) eq
    simp [eq,normPrice,h]
  · simp [eq]

theorem mass_norm {a : ℝ} (ha : 0 < a) (k : ℕ) (p : Price m n) (t : ℕ) (i : Fin m) :
    row (normPrice a k p) i t = 8 * ramp a k (row p i t) := by
  rw [← factor_mul ha,← mul_assoc]
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hp := factor_pos ha (row_pos p i t) k
  unfold weight
  split
  · next eq =>
    simp only [normPrice,eq,abs_mul, abs_of_nonneg hp, abs_of_nonneg (show (0:ℝ) ≤ 8 by norm_num)]
    rfl
  · simp

theorem scalar (f g x y : ℝ) (hf : 0 ≤ f) :
    |8*f*x-8*g*y| ≤ 8*f*|x-y| + 8*|f-g| * |y| := by
  calc
    _ = |8*f*(x-y)+8*(f-g)*y| := by congr 1; ring
    _ ≤ _ := by
      apply le_trans (abs_add_le _ _)
      simp only [abs_mul, abs_of_nonneg hf,abs_of_nonneg (show (0:ℝ) ≤ 8 by norm_num)]
      exact le_rfl

theorem step_bound {a : ℝ} (ha : 0 < a) (k : ℕ) (p : Price m n) (t : ℕ) (i : Fin m) :
    debit (normPrice a k p) i t ≤
      8 * factor a k (row p i t) * debit p i t +
      8 * |factor a k (row p i t) - factor a k (row p i (t+1))| * down p i t := by
  unfold debit down
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  unfold weight
  split
  · next eq =>
    rw [project_norm,eq]
    simp only [normPrice,eq]
    exact scalar _ _ _ _ (factor_pos ha (row_pos p i t) k)
  · simp

theorem scalar_change {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    |factor a k s - factor a k t| * t ≤
    factor a k s * |t-s| + |ramp a k t-ramp a k s| := by
  rw [← abs_of_nonneg ht, ← abs_mul, abs_of_nonneg ht]
  have eq : (factor a k s-factor a k t)*t =
      factor a k s*(t-s)+(ramp a k s-ramp a k t) := by
    rw [← factor_mul ha k s,← factor_mul ha k t]; ring
  rw [eq]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (factor_pos ha hs k),abs_sub_comm (ramp a k s)]
  
theorem sum_step {a : ℝ} (ha : 0 < a) (N : ℕ) (p : Price m n) (t : ℕ) (i : Fin m) :
    ∑ k ∈ Finset.range N, debit (normPrice a k p) i t ≤
      16 * debit p i t + 32*|row p i (t+1)-row p i t| := by
  let s := row p i t
  let u := row p i (t+1)
  have one (k : ℕ) : debit (normPrice a k p) i t ≤
      8 * (factor a k s * (debit p i t + |u-s|) + |ramp a k u - ramp a k s|) := by
    have a1 := step_bound ha k p t i
    have a2 := mul_le_mul_of_nonneg_left (contract p i t)
      (abs_nonneg (factor a k s - factor a k u))
    have a3 := scalar_change ha (row_pos p i t) (row_pos p i (t+1)) k
    unfold s u at *
    linarith
  apply le_trans (Finset.sum_le_sum fun k _ => one k)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_right (sum_factor ha (row_pos p i t) N)
    (add_nonneg (debit_pos p i t) (abs_nonneg (u-s)))
  have d := sum_change ha N u s
  unfold s u at *
  linarith

theorem normalized_row {a : ℝ} (ha : 0 < a) (N : ℕ) (p : Price m n) (i : Fin m) :
    ∑ k ∈ Finset.range N, rowCost (normPrice a k p) i ≤ 80 * rowCost p i := by
  unfold rowCost
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum fun t _ => sum_step ha N p t i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hv := variation p i
  unfold rowCost at hv
  linarith

theorem normalized {a : ℝ} (ha : 0 < a) (N : ℕ) (p : Price m n) :
    ∑ k ∈ Finset.range N, M (normPrice a k p) ≤ 80 * M p := by
  simp_rw [← total]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => normalized_row ha N p i
#print axioms mass_norm
#print axioms normalized
end EdgePrefix.RealTree
