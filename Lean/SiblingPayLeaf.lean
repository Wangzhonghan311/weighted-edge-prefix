import SiblingPayProject
noncomputable section
namespace EdgePrefix.RealTree.SiblingPay
open scoped Classical
open BadColumns (matrix sizes)
set_option maxHeartbeats 1500000
variable {k j n : ℕ} {E : Type} {L : ℝ}

theorem entry_split (l r : Fin k → E) (a c : Fin k → ℝ) (e : E) (i : Fin k) :
    matrix l r a c e i + StaticGeom.residual l r a c e i =
      (if e = l i then a i else 0) - (if e = r i then c i else 0) := by
  simp only [matrix, BadColumns.incidence, Matrix.of_apply, StaticGeom.residual]
  split_ifs <;> ring

variable [Fintype E]

theorem column_split (l r : Fin k → E) (a c : Fin k → ℝ) (Z : E → ℝ) (i : Fin k) :
    a i * Z (l i) - c i * Z (r i) =
      ∑ e, Z e * (matrix l r a c e i + StaticGeom.residual l r a c e i) := by
  simp only [entry_split, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
  simp [mul_comm]

variable {l r : Fin k → E} {a c : Fin k → ℝ} {s : Fin j → Fin k}
  {U : (Fin k → Bool) → StaticGeom.Point (Fin k)}

/-- Exact cancellation on one leaf, before taking absolute values. -/
theorem cancel_at_leaf
    (P : StaticGeom.Payoff s (matrix l r a c) (StaticGeom.residual l r a c) (sizes l r a c) U)
    (Z : E → ℝ) (bits : Fin k → Bool) :
    (∑ i, (a i * Z (l i) - c i * Z (r i)) * U bits i) =
      ∑ e, Z e * StaticGeom.form (StaticGeom.residual l r a c e) (U bits) := by
  simp_rw [column_split l r a c Z, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib]
  change Z e * (StaticGeom.form (matrix l r a c e) (U bits) +
    StaticGeom.form (StaticGeom.residual l r a c e) (U bits)) = _
  rw [P.cancel, zero_add]

theorem terminal_bound
    (P : StaticGeom.Payoff s (matrix l r a c) (StaticGeom.residual l r a c) (sizes l r a c) U)
    (Z : E → MetricGeom.Ball n L) (bits : MetricGeom.Hist n → Fin k → Bool) :
    (∑ i, pairing (MetricGeom.charge (a i) (c i) (Z (l i)).val (Z (r i)).val)
      (fun z => U (bits z) i)) ≤ 2560 * (L * ∑ e, sizes l r a c e) := by
  unfold pairing
  rw [Finset.sum_comm]
  calc
    _ = ∑ z : MetricGeom.Hist n, ∑ e,
        (Z e).val z * StaticGeom.form (StaticGeom.residual l r a c e) (U (bits z)) := by
      exact Finset.sum_congr rfl fun z _ => cancel_at_leaf P (fun e => (Z e).val z) (bits z)
    _ ≤ 2560 * (L * ∑ e, sizes l r a c e) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑ z, |(Z e).val z| * (2560 * sizes l r a c e) := by
          apply Finset.sum_le_sum
          intro z _
          apply (le_abs_self _).trans
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (P.residual e (bits z)) (abs_nonneg _)
        _ = MetricGeom.mass (Z e).val * (2560 * sizes l r a c e) :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ L * (2560 * sizes l r a c e) := mul_le_mul_of_nonneg_right (Z e).property
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ = _ := by ring

#print axioms cancel_at_leaf
#print axioms terminal_bound
end EdgePrefix.RealTree.SiblingPay
