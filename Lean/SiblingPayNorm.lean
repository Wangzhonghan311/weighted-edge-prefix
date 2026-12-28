import SiblingPayLeaf
noncomputable section
namespace EdgePrefix.RealTree.SiblingPay
open scoped Classical
open BadColumns (sizes)
set_option maxHeartbeats 1500000
variable {k : ℕ} {E : Type} [Fintype E] {L b : ℝ}

/-- In either order of the coefficients there is only one possible residual entry. -/
theorem column_sq (l r : Fin k → E) (a c : Fin k → ℝ) (i : Fin k) :
    (∑ e, (StaticGeom.residual l r a c e i)^2) = (a i - c i)^2 := by
  rcases le_total (a i) (c i) with h|h
  · have t (e : E) : StaticGeom.residual l r a c e i =
        if e = l i then a i - c i else 0 := by
      simp [StaticGeom.residual, max_eq_right h]
    simp [t, ite_pow]
  · have t (e : E) : StaticGeom.residual l r a c e i =
        if e = r i then a i - c i else 0 := by
      simp only [StaticGeom.residual, max_eq_left h, sub_self, ite_self]
      split_ifs <;> ring
    simp [t, ite_pow]

theorem size_energy (l r : Fin k → E) (a c : Fin k → ℝ) :
    (∑ e, (L * sizes l r a c e)^2) = ∑ i, (L * |a i - c i|)^2 := by
  simp_rw [mul_pow, ← sizes_sq, sq_abs]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [column_sq, Finset.mul_sum]

theorem size_bound (l r : Fin k → E) (a c x : Fin k → ℝ)
    (hL : 0 ≤ L) (hd : ∀ i, x i ≤ b) (hc : ∀ i, L * |a i - c i| ≤ x i) :
    L * (∑ e, sizes l r a c e) ≤ Real.sqrt ((Fintype.card E : ℝ) * b * ∑ i, x i) := by
  have en : (∑ e, (L * sizes l r a c e)^2) ≤ b * ∑ i, x i := by
    rw [size_energy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := (hc i).trans (hd i)
    have nn := mul_nonneg hL (abs_nonneg (a i - c i))
    rw [sq]
    exact mul_le_mul h (hc i) nn (nn.trans h)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : E => (1 : ℝ))
    (fun e => L * sizes l r a c e)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] at cs
  apply Real.le_sqrt_of_sq_le
  rw [Finset.mul_sum, mul_assoc (Fintype.card E : ℝ)]
  exact cs.trans (mul_le_mul_of_nonneg_left en (by positivity))

variable {m n : ℕ} {v : Fin n → Edge m} {p : Price m n}

theorem actual_coeff (u : UnitGroup v p L) (t : Slice v p L) :
    L * |(v t.val).a - (v t.val).c| ≤ d v p t.val := by
  have hs := scale_spec u t
  have h := RowMetric.retained_of_good v p t.val u t.property hs.1 hs.2
  have c := h.coeff
  change L * |(v t.val).a - (v t.val).c| ≤
    3 * MetricGeom.jump (RowMetric.q v p t.val) / 5 at c
  rw [RowMetric.jump_eq_d] at c
  have nn : 0 ≤ d v p t.val := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith only [nn,c]

#print axioms column_sq
#print axioms size_bound
#print axioms actual_coeff
end EdgePrefix.RealTree.SiblingPay
