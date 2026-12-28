module

public import Proof.CubeMoment

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def fee (a : D) : ℝ := 1 + if a = 59 then 118 else 0
theorem fee_nonneg (a : D) : 0 ≤ fee a := by unfold fee; split <;> norm_num
theorem fee_sum : ∑ a : D, fee a = 237 := by
  simp [fee,Finset.sum_add_distrib,D]; norm_num

def height (a : D) : ℕ := min (a.val+1) (119-a.val)
theorem height_eq (a : D) : (height a:ℝ) = tent a := by
  have hh : a.val ≤ 119 := a.isLt.le
  unfold height tent val
  rw [Nat.cast_min,Nat.cast_add,Nat.cast_sub hh]
  norm_num
  simp only [min_def,abs_eq_max_neg,max_def]
  split_ifs <;> linarith
theorem fourth : 289000000 ≤ ∑ a : D, (wt a)^2 := by
  have h : 289000000 ≤ ∑ a : D, (height a)^4 := by decide +kernel
  have e : (289000000:ℝ) ≤ ∑ a : D, (height a:ℝ)^4 := by exact_mod_cast h
  simp only [wt,←height_eq,←pow_mul]
  exact e

variable {k : ℕ}
def others (i : Fin k) (x : X k) := ∏ j ∈ Finset.univ.erase i, wt (x j)
theorem others_nn (i : Fin k) (x : X k) : 0 ≤ others i x :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _
theorem box_at (i : Fin k) (x : X k) : box x = wt (x i) * others i x :=
  (Finset.mul_prod_erase _ (fun j => wt (x j)) (Finset.mem_univ i)).symm
def column (i : Fin k) (a : D) (x : X k) := if x i = a then others i x else 0

def act (i : Fin k) (e : D ≃ D) (x : X k) : X k := fun j =>
  if j = i then e (x j) else x j
def perm (i : Fin k) (e : D ≃ D) : X k ≃ X k :=
  ⟨act i e,act i e.symm,
   by intro x; funext j; by_cases h : j=i <;> simp [act,h],
   by intro x; funext j; by_cases h : j=i <;> simp [act,h]⟩
theorem act_others (i : Fin k) (e : D ≃ D) (x : X k) :
    others i (act i e x) = others i x := by
  apply Finset.prod_congr rfl
  intro j hj
  simp [act,(Finset.mem_erase.mp hj).1]
def bill (i : Fin k) (a : D) (F : Point (Fin k) → ℝ) :=
  ∑ p : P k, F (dif p) * (column i a p.1 * column i a p.2)

theorem same_bill (i : Fin k) (a b : D) (F : Point (Fin k) → ℝ) :
    bill i a F = bill i b F := by
  let e := Equiv.swap a b
  let u := perm i e
  have c (x : X k) : column i b (u x) = column i a x := by
    change column i b (act i e x) = _
    have he : (act i e x) i = b ↔ x i = a := by
      have eq : e a = b := Equiv.swap_apply_left _ _
      simp only [act,ite_true,← eq,e.injective.eq_iff]
    simp only [column,he,act_others]
  apply Fintype.sum_equiv (Equiv.prodCongr u u)
  rintro ⟨x,y⟩
  change _ = F (dif (u x,u y)) * (column i b (u x) * column i b (u y))
  rw [c,c]
  by_cases hx : x i = a
  · by_cases hy : y i = a
    · have key : dif (u x,u y) = dif (x,y) := by
        funext j
        by_cases h : j = i <;> simp [dif,u,perm,pt,act,h,hx,hy]
      rw [key]
    · simp [column,hy]
  · simp [column,hx]
end Cube
