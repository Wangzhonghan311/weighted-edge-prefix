module

public import Proof.CubeTilt

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom
open scoped Classical
set_option maxHeartbeats 2000000
variable {R : Type} {k : ℕ}
theorem prodLoss (a b c : R → ℝ) (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (nc : ∀ i, 0 ≤ c i) (diff : ∀ i, a i - b i ≤ c i) (S : Finset R) :
    S.prod a - S.prod b ≤ ∑ i ∈ S, c i * (S.erase i).prod a := by
  induction S using Finset.induction with
  | empty => simp
  | @insert j S hj ih =>
    have shift : ∑ i ∈ S, c i * ((insert j S).erase i).prod a =
        a j * ∑ i ∈ S, c i * (S.erase i).prod a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have ne : j ≠ i := by rintro rfl; contradiction
      rw [Finset.erase_insert_of_ne ne,Finset.prod_insert (by simp [hj,ne])]
      ring
    rw [Finset.prod_insert hj,Finset.prod_insert hj,Finset.sum_insert hj,
      Finset.erase_insert hj,shift]
    have pa : 0 ≤ S.prod a := Finset.prod_nonneg fun i _ => na i
    have pc : 0 ≤ ∑ i ∈ S, c i * (S.erase i).prod a := Finset.sum_nonneg
      fun i _ => mul_nonneg (nc i) (Finset.prod_nonneg fun j _ => na j)
    rcases le_total (S.prod a) (S.prod b) with lo|lo
    · linarith only [mul_le_mul_of_nonneg_left lo (nb j),
        mul_le_mul_of_nonneg_right (diff j) pa, mul_nonneg (na j) pc]
    · linarith only [mul_le_mul_of_nonneg_left ih (na j),
        mul_le_mul_of_nonneg_right (diff j) (Finset.prod_nonneg (s:=S) fun i _ => nb i),
        mul_le_mul_of_nonneg_left lo (nc j)]
variable (w : Window) (A : R → Fin k → ℝ)

def sides (S : Finset R) (i : Fin k) (z : Point (Fin k)) :=
  tilt w A S (shift i (5/2) z) * tilt w A S (shift i (-(5/2)) z)
def toll (i : Fin k) (r : R) := 90 * (5/2 * A r i)^2 / 1280^2

theorem form_shift (a : Point (Fin k)) (i : Fin k) (x : Point (Fin k)) (h : ℝ) :
    form a (shift i h x) = form a x + h*a i := by
  simp [form,shift,mul_add,mul_ite,Finset.sum_add_distrib,mul_comm]
theorem sides_nn (S : Finset R) (i : Fin k) (z : Point (Fin k)) : 0 ≤ sides w A S i z :=
  mul_nonneg (tilt_nn _ _ _ _) (tilt_nn _ _ _ _)
theorem windowCost (S : Finset R) (i : Fin k) (z : Point (Fin k)) :
    K w A S z - sides w A S i z ≤ ∑ r ∈ S, toll A i r * K w A (S.erase r) z := by
  unfold K sides tilt
  simp only [← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply prodLoss
  · intro; exact sq_nonneg _
  · intro; exact mul_nonneg (w.nonneg _) (w.nonneg _)
  · intro; unfold toll; positivity
  · intro j
    rw [form_shift,form_shift,neg_mul,← sub_eq_add_neg]
    exact w.bend _ _

theorem totalBend [Fintype R] (ha : Admissible A) (i : Fin k) :
    mass (K w A Finset.univ) - mass (sides w A Finset.univ i)
      ≤ 1/200 * mass (K w A Finset.univ) := by
  let S : Finset R := Finset.univ
  have hh (p : P k) : pair (K w A S) p - pair (sides w A S i) p ≤
      ∑ r ∈ S, toll A i r * pair (K w A (S.erase r)) p := by
    unfold pair
    rw [← mul_sub]
    apply le_trans (mul_le_mul_of_nonneg_left (windowCost w A S i (dif p))
      (mul_nonneg (box_pos _).le (box_pos _).le))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => le_of_eq (by ring)
  have h := Finset.sum_le_sum (s:=Finset.univ) fun p _ => hh p
  rw [Finset.sum_sub_distrib,Finset.sum_comm] at h
  refine h.trans ?_
  have b : (∑ r ∈ S, toll A i r) * 4 ≤ 1/200 := by
    have id (r) : toll A i r = (90*(5/2)^2/1280^2) * A r i ^ 2 := by unfold toll; ring
    simp_rw [id]
    rw [← Finset.mul_sum]
    unfold S
    linarith only [ha.cols i]
  apply le_trans _ (mul_le_mul_of_nonneg_right b (mass_pos w A S).le)
  rw [mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r hr
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (omit_one w A (ha.rows r) S hr) (by unfold toll; positivity)

end Cube
