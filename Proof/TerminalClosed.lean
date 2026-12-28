module

public import Proof.CubeMatch
public import Proof.PDWindow
public import Proof.PairLaw
public import Proof.TerminalBridge

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom
open scoped Classical
set_option maxHeartbeats 2300000
variable {R : Type} [Fintype R] {k : ℕ} (w : Window) (A : R → Fin k → ℝ)
theorem tolls (ha : Admissible A) (i : Fin k) :
    (∑ p : P k, box p.1 * box p.2 *
       ∑ r, toll A i r * K w A (Finset.univ.erase r) (dif p)) ≤
       1/200 * mass (K w A Finset.univ) := by
  let S : Finset R := Finset.univ
  have b : (∑ r ∈ S, toll A i r) * 4 ≤ 1/200 := by
    have id (r) : toll A i r = (90*(5/2)^2/1280^2) * A r i ^ 2 := by unfold toll; ring
    simp_rw [id]
    rw [← Finset.mul_sum]
    unfold S
    linarith only [ha.cols i]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right b (mass_pos w A S).le)
  rw [mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r hr
  apply le_trans _ (mul_le_mul_of_nonneg_left (omit_one w A (ha.rows r) S hr)
    (show 0 ≤ toll A i r by unfold toll; positivity))
  rw [mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  unfold pair S
  exact le_of_eq (by ring)

theorem match_budget (ha : Admissible A) (i : Fin k) :
    49/50 * (∑ p, amp w A p ^ 2) ≤ ∑ p, credit w A i p := by
  have b := Finset.sum_le_sum (s:=Finset.univ) fun p _ => pointCost w A i p
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at b
  have h := b.trans (add_le_add
    (fee_budget i _ (K_nn w A Finset.univ) (K_neg w A _) (gram_pd w A _)) (tolls w A ha i))
  rw [mass_amp]
  unfold mass at h ⊢
  linarith only [h]

theorem branch (ha : Admissible A) : ∃ y, Plan (Within A 1280) y := by
  let w := PDWindow.window
  have pos : 0 < ∑ p, amp w A p ^ 2 := by rw [mass_amp]; exact mass_pos _ _ _
  apply law A (amp w A) (amp_nn _ _) (amp_symm _ _) pos (amp_supp _ _)
  intro i
  refine ⟨move i inc,move i dec,credit w A i,?_,?_,?_,match_budget w A ha i⟩
  · intro p
    unfold credit
    split
    · exact mul_nonneg (amp_nn _ _ _) (amp_nn _ _ _)
    · exact le_rfl
  · intro p
    unfold credit
    split
    · exact le_rfl
    · exact mul_nonneg (amp_nn _ _ _) (amp_nn _ _ _)
  · intro p hp
    have hl : live (p.1 i) := by
      by_contra hn
      simp [credit,hn] at hp
    obtain ⟨a,b⟩ := move_dif i p hl
    rw [a,b]
    funext j
    by_cases hj : j=i <;> simp [shift,hj] <;> ring
end Cube

namespace EdgePrefix.RealTree
theorem terminalClosed : TerminalClaim := by
  apply via_plan
  intro R inst j A ha
  exact Cube.branch A ha
theorem from_rounds (r : RoundClaim) : Target :=
  conditional_target terminalClosed r
end EdgePrefix.RealTree
