module

public import Mathlib.Algebra.Order.Star.Real
public import Proof.BadColumns
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Matrix
noncomputable section
namespace BadColumns
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
omit [DecidableEq I] in
theorem real_amgm (x : I → ℝ) (p : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ ((∑ i, x i) / Fintype.card I) ^ Fintype.card I := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    have b := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) x
      (by intros; norm_num) (by simp [Fintype.card_pos]) (fun i _ => p i)
    simp only [Real.rpow_one,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at b
    have hp := Finset.prod_nonneg (s:=Finset.univ) fun i _ => p i
    have c := pow_le_pow_left₀ (Real.rpow_nonneg hp _) b (Fintype.card I)
    rw [Real.rpow_inv_natCast_pow hp Fintype.card_pos.ne'] at c
    exact c
theorem gram_amgm (A : Matrix I T ℝ) :
    (A * Aᵀ).det ≤ ((A * Aᵀ).trace / Fintype.card I)^Fintype.card I := by
  have h : (A * Aᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose A
  rw [h.isHermitian.det_eq_prod_eigenvalues,h.isHermitian.trace_eq_sum_eigenvalues]
  apply real_amgm
  intro i
  simpa using h.eigenvalues_nonneg i
end BadColumns
