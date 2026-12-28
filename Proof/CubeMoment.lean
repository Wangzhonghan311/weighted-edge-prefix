module

public import Proof.CubeBase

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom Matrix
set_option maxHeartbeats 2000000
variable {k : ℕ}
def Gram (F : Point (Fin k) → ℝ) : Matrix (X k) (X k) ℝ :=
  Matrix.of fun x y => F (pt x - pt y)

theorem energy (F : Point (Fin k) → ℝ) (h : (Gram F).PosSemidef) (g : X k → ℝ) :
    0 ≤ ∑ p : P k, F (dif p) * (g p.1 * g p.2) := by
  have q := h.dotProduct_mulVec_nonneg g
  rw [Fintype.sum_prod_type]
  apply q.trans
  apply Finset.sum_le_sum
  intro x _
  simp only [Pi.star_apply,star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum,Gram,of_apply]
  apply Finset.sum_le_sum
  intro y _
  unfold dif
  ring_nf
  exact le_rfl

theorem cross_pos (a : Point (Fin k)) (F : Point (Fin k) → ℝ)
    (h : (Gram F).PosSemidef) :
    0 ≤ ∑ p : P k, pair F p * (form a (pt p.1) * form a (pt p.2)) := by
  refine (energy F h (fun x => box x * form a (pt x))).trans ?_
  apply Finset.sum_le_sum
  intro p _
  unfold pair
  ring_nf
  exact le_rfl

theorem reflected (a : Point (Fin k)) (F : Point (Fin k) → ℝ) :
    ∑ p, pair F p * (∑ i, term a i p)^2 =
      ∑ p, pair F p * (∑ i, (term a i p)^2) := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (p : P k) (i : Fin k) =>
    ∑ j, pair F p * (term a j p * term a i p))]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (p : P k) (i : Fin k) =>
    pair F p * (term a i p * term a i p))]
  apply Fintype.sum_congr
  intro i
  rw [Finset.sum_comm]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ ne => off a j i ne F

theorem diag (a : Point (Fin k)) (ha : ∑ i, (a i)^2 ≤ 1) (p : P k) :
    ∑ i, (term a i p)^2 ≤ 87025 := by
  calc
    _ ≤ ∑ i, (a i)^2 * 87025 := by
      apply Finset.sum_le_sum
      intro i _
      rw [term,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have b (x : X k) : |pt x i| ≤ 295/2 := by
        rw [pt,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5/2)]
        linarith [val_bound (x i)]
      have hh := abs_add_le (pt p.1 i) (pt p.2 i)
      have hc : |pt p.1 i+pt p.2 i| ≤ 295 := by linarith [b p.1,b p.2]
      exact (sq_le_sq.mpr (hc.trans (le_abs_self _))).trans (by norm_num)
    _ ≤ _ := by rw [← Finset.sum_mul]; linarith

theorem variance (a : Point (Fin k)) (ha : ∑ i, (a i)^2 ≤ 1)
    (F : Point (Fin k) → ℝ) (h : (Gram F).PosSemidef) (nn : ∀ x, 0 ≤ F x) :
    ∑ p, pair F p * (form a (dif p))^2 ≤ 87025 * mass F := by
  have id (p : P k) : pair F p * (form a (dif p))^2 =
      pair F p * (∑ i, term a i p)^2 -
        4 * (pair F p * (form a (pt p.1) * form a (pt p.2))) := by
    simp only [dif,Pi.sub_apply,term,form,mul_add,mul_sub,Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  simp_rw [id]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,reflected]
  apply le_trans (sub_le_self _ (mul_nonneg (by norm_num) (cross_pos a F h)))
  rw [mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_comm 87025]
  exact mul_le_mul_of_nonneg_left (diag a ha p)
    (mul_nonneg (mul_nonneg (box_pos _).le (box_pos _).le) (nn _))
end Cube
