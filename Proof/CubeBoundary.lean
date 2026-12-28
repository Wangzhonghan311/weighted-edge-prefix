module

public import Proof.CubeWall

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom Matrix
set_option maxHeartbeats 2400000
variable {k : ℕ}
theorem diagonal_budget (i : Fin k) (a : D) (F : Point (Fin k) → ℝ) (nn : ∀ z, 0 ≤ F z) :
    289000000 * bill i a F ≤ mass F := by
  have b : 0 ≤ bill i a F := by
    have c (x : X k) : 0 ≤ column i a x := by unfold column; split; exact others_nn _ _; exact le_rfl
    exact Finset.sum_nonneg fun p _ => mul_nonneg (nn _) (mul_nonneg (c _) (c _))
  apply (mul_le_mul_of_nonneg_right fourth b).trans
  rw [Finset.sum_mul]
  have rr : (∑ j : D, (wt j)^2 * bill i a F) = ∑ j : D, (wt j)^2 * bill i j F :=
    Fintype.sum_congr _ _ fun j => by rw [same_bill i a j F]
  rw [rr]
  simp only [bill,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  rw [Finset.sum_eq_single_of_mem (p.1 i) (Finset.mem_univ _)
    (fun j _ ne => by simp [column,Ne.symm ne])]
  by_cases h : p.2 i = p.1 i
  · simp only [pair,column,ite_true,h,box_at i]; ring_nf; exact le_rfl
  · simp only [column,ite_true,ite_eq_right h,mul_zero]
    exact mul_nonneg (mul_nonneg (box_pos _).le (box_pos _).le) (nn _)

def strip (i : Fin k) (a : D) (F : Point (Fin k) → ℝ) :=
  ∑ p : P k, F (dif p) * (column i a p.1 * box p.2)
theorem strip_cost (i : Fin k) (a : D) (F : Point (Fin k) → ℝ)
    (nn : ∀ z, 0 ≤ F z) (ev : ∀ z, F (-z) = F z) (pd : (Gram F).PosSemidef) :
    17000 * strip i a F ≤ mass F := by
  have sw : (∑ p : P k, F (dif p) * (box p.1 * column i a p.2)) = strip i a F := by
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    rintro ⟨x,y⟩
    have he : dif (y,x) = -dif (x,y) := by simp [dif]
    change _ = F (dif (y,x)) * (column i a y * box x)
    rw [he,ev,mul_comm (column i a y)]
  have c := energy F pd (fun x => box x - 17000 * column i a x)
  have id (p : P k) : F (dif p) * ((box p.1 - 17000*column i a p.1) *
      (box p.2 - 17000*column i a p.2)) = pair F p -
      17000 * (F (dif p) * (box p.1 * column i a p.2)) -
      17000 * (F (dif p) * (column i a p.1 * box p.2)) +
      289000000 * (F (dif p) * (column i a p.1 * column i a p.2)) := by
    unfold pair; ring
  simp_rw [id] at c
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,sw] at c
  change 0 ≤ mass F - 17000 * strip i a F - 17000 * strip i a F + 289000000 * bill i a F at c
  linarith only [c,diagonal_budget i a F nn]

def edgeFee (i : Fin k) (x : X k) := fee (x i) * others i x
theorem fee_budget (i : Fin k) (F : Point (Fin k) → ℝ)
    (nn : ∀ z, 0 ≤ F z) (ev : ∀ z, F (-z) = F z) (pd : (Gram F).PosSemidef) :
    (∑ p : P k, edgeFee i p.1 * box p.2 * F (dif p)) ≤ 3/200 * mass F := by
  have b := Finset.sum_le_sum (s:=Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (strip_cost i a F nn ev pd) (fee_nonneg a)
  rw [← Finset.sum_mul,fee_sum] at b
  have e : (∑ a, fee a * (17000 * strip i a F)) =
      17000 * ∑ p : P k, edgeFee i p.1 * box p.2 * F (dif p) := by
    simp only [strip,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro p
    rw [Finset.sum_eq_single_of_mem (p.1 i) (Finset.mem_univ _)
       (fun j _ ne => by simp [column,Ne.symm ne])]
    simp only [edgeFee,column,ite_true]
    ring
  rw [e] at b
  have pos : 0 ≤ mass F := Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (box_pos _).le (box_pos _).le) (nn _)
  linarith only [b,pos]
end Cube
