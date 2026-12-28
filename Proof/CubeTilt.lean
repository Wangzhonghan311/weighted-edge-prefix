module

public import Proof.CubeMoment

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom Matrix
open scoped Classical
set_option maxHeartbeats 2000000
variable {R : Type} {k : ℕ} (w : Window) (A : R → Fin k → ℝ)
def tilt (S : Finset R) (z : Point (Fin k)) := ∏ r ∈ S, w.f (form (A r) z)
def K (S : Finset R) (z : Point (Fin k)) := (tilt w A S z)^2
theorem K_nn (S : Finset R) (z : Point (Fin k)) : 0 ≤ K w A S z := sq_nonneg _
theorem tilt_nn (S : Finset R) (z : Point (Fin k)) : 0 ≤ tilt w A S z :=
  Finset.prod_nonneg fun _ _ => w.nonneg _
theorem K_zero (S : Finset R) : K w A S 0 = 1 := by
  simp [K,tilt,form,w.norm]
theorem K_neg (S : Finset R) (z : Point (Fin k)) : K w A S (-z) = K w A S z := by
  simp [K,tilt,form,mul_neg,Finset.sum_neg_distrib,w.even]
theorem K_insert {S : Finset R} {r : R} (hr : r ∉ S) (z : Point (Fin k)) :
    K w A (insert r S) z = w.f (form (A r) z)^2 * K w A S z := by
  rw [K,tilt,Finset.prod_insert hr,mul_pow]; rfl
theorem gram_pd (S : Finset R) : (Gram (K w A S)).PosSemidef := by
  induction S using Finset.induction with
  | empty =>
    have h := posSemidef_vecMulVec_self_star (fun _ : X k => (1:ℝ))
    have e : Gram (K w A ∅) = vecMulVec (fun _ => 1) (star (fun _ => (1:ℝ))) := by
      ext i j
      simp [Gram,K,tilt,vecMulVec_apply]
    rw [e]; exact h
  | @insert r S hs ih =>
    have h := w.psd (fun x : X k => form (A r) (pt x))
    convert (h.hadamard h).hadamard ih using 1
    ext i j
    simp only [Gram,of_apply,K_insert w A hs,hadamard_apply,form,Pi.sub_apply,
      mul_sub,Finset.sum_sub_distrib,sq]

theorem pair_nn (S : Finset R) (p : P k) : 0 ≤ pair (K w A S) p :=
  mul_nonneg (mul_nonneg (box_pos _).le (box_pos _).le) (K_nn _ _ _ _)
theorem mass_pos (S : Finset R) : 0 < mass (K w A S) := by
  let x : X k := fun _ => 0
  have h : 0 < pair (K w A S) (x,x) := by
    simp only [pair,dif,sub_self,K_zero,mul_one]
    exact mul_pos (box_pos _) (box_pos _)
  exact h.trans_le (Finset.single_le_sum (f:=pair (K w A S)) (fun p _ => pair_nn w A S p)
    (Finset.mem_univ _))

theorem omit_one {r : R} (ha : ∑ i, (A r i)^2 ≤ 1) (S : Finset R) (hr : r ∈ S) :
    mass (K w A (S.erase r)) ≤ 4 * mass (K w A S) := by
  let T := S.erase r
  have hi : insert r T = S := Finset.insert_erase hr
  have hh (p : P k) :
      pair (K w A T) p - pair (K w A S) p ≤
      14/1280^2 * (pair (K w A T) p * (form (A r) (dif p))^2) := by
    have eq : K w A S (dif p) = w.f (form (A r) (dif p))^2 * K w A T (dif p) :=
      hi ▸ K_insert w A (show r ∉ T from Finset.notMem_erase _ _) (dif p)
    have ht := mul_le_mul_of_nonneg_left (w.loss (form (A r) (dif p))) (pair_nn w A T p)
    unfold pair at ht ⊢
    rw [eq]
    linarith only [ht]
  have agg := Finset.sum_le_sum (s:=Finset.univ) fun p _ => hh p
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at agg
  have var := variance _ ha _ (gram_pd w A T) (K_nn w A T)
  have nz := mass_pos w A T
  change mass (K w A T) - mass (K w A S) ≤ _ at agg
  change mass (K w A T) ≤ _
  linarith only [var,nz,agg]
end Cube
