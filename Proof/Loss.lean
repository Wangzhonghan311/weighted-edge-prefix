module

public import Proof.Variation

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1600000
variable {m n : ℕ}

def both (p : Price m n) (h : Hist n) (i : Fin m) := p ((h,true),i) + p ((h,false),i)
def dropAt (p : Price m n) (h : Hist n) (i : Fin m) :=
  |p ((h,true),i)| + |p ((h,false),i)| - |both p h i|
def shrink (p : Price m n) (i : Fin m) (t : Fin n) :=
  layer t (fun h => dropAt p h i)
def weighted (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :=
  (v t).a * shrink p (v t).i t + (v t).c * shrink p (v t).j t

theorem drop_pos (p : Price m n) (h : Hist n) (i : Fin m) : 0 ≤ dropAt p h i :=
  sub_nonneg.mpr (abs_add_le _ _)

theorem shrink_pos (p : Price m n) (i : Fin m) (t : Fin n) :
    0 ≤ shrink p i t := Finset.sum_nonneg fun _ _ => drop_pos _ _ _

theorem proj_expand (p : Price m n) (c : Child n) (i : Fin m) :
    project p (c,i) = ∑ h, if parent h = some c then both p h i else 0 := by
  unfold project
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_bool]
  by_cases e : parent h = some c <;> simp [e,both]

theorem proj_bill (p : Price m n) (i : Fin m) :
    ∑ c, |project p (c,i)| ≤ ∑ h, |both p h i| := by
  have one (c : Child n) : |project p (c,i)| ≤
      ∑ h, if parent h = some c then |both p h i| else 0 := by
    rw [proj_expand]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro h _
    split <;> simp
  apply le_trans (Finset.sum_le_sum fun c _ => one c)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro h _
  cases parent h <;> simp

theorem shrink_row (p : Price m n) (i : Fin m) :
    ∑ t, shrink p i t ≤ ∑ c, |p (c,i) - project p (c,i)| := by
  have h : ∑ c, |p (c,i)| ≤ ∑ c, (|p (c,i) - project p (c,i)| + |project p (c,i)|) := by
    apply Finset.sum_le_sum
    intro c _
    simpa using abs_add_le (p (c,i)-project p (c,i)) (project p (c,i))
  rw [Finset.sum_add_distrib] at h
  have exp : ∑ c, |p (c,i)| =
      ∑ h, (|p ((h,true),i)| + |p ((h,false),i)|) := by
    rw [Fintype.sum_prod_type]
    simp
  rw [exp] at h
  change ∑ t, ∑ b : Fin t.val → Bool, dropAt p (⟨t,b⟩:Hist n) i ≤ _
  rw [← Fintype.sum_sigma (fun h : Hist n => dropAt p h i)]
  unfold dropAt
  rw [Finset.sum_sub_distrib]
  linarith only [h,proj_bill p i]

theorem weighted_layer (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :
    2 * weighted v p t ≤ ∑ i, shrink p i t := by
  let e := v t
  have part : ∑ i ∈ ({e.i,e.j} : Finset (Fin m)), shrink p i t ≤ ∑ i, shrink p i t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => shrink_pos _ _ _)
  rw [Finset.sum_pair e.distinct] at part
  have aa := mul_le_mul_of_nonneg_right e.ha.2 (shrink_pos p e.i t)
  have cc := mul_le_mul_of_nonneg_right e.hc.2 (shrink_pos p e.j t)
  change 2 * (e.a * shrink p e.i t + e.c * shrink p e.j t) ≤ _
  linarith

theorem total_weighted (v : Fin n → Edge m) (p : Price m n) :
    2 * ∑ t, weighted v p t ≤ M p := by
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun t _ => weighted_layer v p t)
  rw [Finset.sum_comm]
  unfold M
  rw [Fintype.sum_prod_type,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
       (f:=fun (c : Child n) i => |p (c,i) - project p (c,i)|)]
  exact Finset.sum_le_sum fun i _ => shrink_row p i
end EdgePrefix.RealTree
