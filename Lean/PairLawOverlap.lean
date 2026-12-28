import PairLawFiber
noncomputable section
namespace Cube.PairLaw
open scoped Classical
set_option maxHeartbeats 1200000
variable {α β : Type} [Fintype α]

/-- A partial overlap need only align the pairs to which it assigns positive mass. -/
theorem overlap (X Y : α → β) (u v h : α → ℝ)
    (hn : ∀ p, 0 ≤ h p) (hp : ∀ p, h p ≤ u p * v p)
    (align : ∀ p, 0 < h p → X p = Y p) (z : β) :
    fiber X h z ≤ Real.sqrt (fiber X (fun p => (u p)^2) z) *
      Real.sqrt (fiber Y (fun p => (v p)^2) z) := by
  let f : α → ℝ := fun p => if X p = z then u p else 0
  let g : α → ℝ := fun p => if Y p = z then v p else 0
  have fx : ∑ p, (f p)^2 = fiber X (fun p => (u p)^2) z := by
    simp [fiber, Finset.sum_filter, f, ite_pow]
  have gy : ∑ p, (g p)^2 = fiber Y (fun p => (v p)^2) z := by
    simp [fiber, Finset.sum_filter, g, ite_pow]
  rw [← fx, ← gy]
  apply le_trans _ (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g)
  rw [fiber, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  by_cases hx : X p = z
  · by_cases hy : Y p = z
    · simpa only [f,g,ite_eq_left hx,ite_eq_left hy] using hp p
    · have hz : h p = 0 := ((hn p).eq_or_lt.resolve_right
        (fun c => hy ((align p c).symm.trans hx))).symm
      simp [hz,f,g,hy]
  · simp [f,hx]

/-- The second finite Cauchy–Schwarz estimate is on the spatial positions.
It keeps the complete two marginals, including unmatched wraparound atoms. -/
theorem l1_of_overlap (S : Finset β) (F G : β → ℝ) {Z : ℝ}
    (hZ : 0 ≤ Z) (hf : ∀ z, 0 ≤ F z) (hg : ∀ z, 0 ≤ G z)
    (sf : ∑ z ∈ S, F z = Z) (sg : ∑ z ∈ S, G z = Z)
    (ov : (49/50:ℝ) * Z ≤ ∑ z ∈ S, Real.sqrt (F z) * Real.sqrt (G z)) :
    (∑ z ∈ S, |F z - G z|) ≤ (2/5:ℝ) * Z := by
  let d := fun z => |Real.sqrt (F z) - Real.sqrt (G z)|
  let b := fun z => Real.sqrt (F z) + Real.sqrt (G z)
  have diff (z : β) : |F z - G z| = d z * b z := by
    have e : (Real.sqrt (F z) - Real.sqrt (G z)) *
        (Real.sqrt (F z) + Real.sqrt (G z)) = F z - G z := by
      calc
        _ = (Real.sqrt (F z))^2 - (Real.sqrt (G z))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hf z), Real.sq_sqrt (hg z)]
    rw [← e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have d2 (z : β) : (d z)^2 =
      F z + G z - 2 * (Real.sqrt (F z) * Real.sqrt (G z)) := by
    unfold d
    rw [sq_abs, sub_sq, Real.sq_sqrt (hf z), Real.sq_sqrt (hg z)]
    ring
  have b2 (z : β) : (b z)^2 ≤ 2 * (F z + G z) := by
    have h := sq_nonneg (Real.sqrt (F z) - Real.sqrt (G z))
    rw [sub_sq, Real.sq_sqrt (hf z), Real.sq_sqrt (hg z)] at h
    unfold b
    rw [add_sq, Real.sq_sqrt (hf z), Real.sq_sqrt (hg z)]
    linarith only [h]
  have sd : (∑ z ∈ S, (d z)^2) ≤ Z / 25 := by
    simp_rw [d2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sf,sg]
    linarith only [ov]
  have sb : (∑ z ∈ S, (b z)^2) ≤ 4*Z := by
    apply (Finset.sum_le_sum fun z _ => b2 z).trans
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sf, sg]
    linarith
  simp_rw [diff]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hZ)
  apply (Finset.sum_mul_sq_le_sq_mul_sq S d b).trans
  apply (mul_le_mul sd sb (Finset.sum_nonneg fun z _ => sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

#print axioms overlap
#print axioms l1_of_overlap
end Cube.PairLaw
