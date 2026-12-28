module

public import Proof.Spec
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Corollary 2, in the original real coordinates. Each column is
oriented before choosing a signing on the doubled space. The final
single signing is pulled back to all rows and all prefixes together. -/
namespace EdgePrefix

/-- At most two nonzero real entries per column and genuine ℓ₁ norm
at most one. The dimension and length can both be zero. -/
def SparseTarget : Prop :=
  ∀ (m n : ℕ) (v : Fin n → Fin m → ℝ),
    (∀ t : Fin n, (Finset.univ.filter (fun r : Fin m => v t r ≠ 0)).card ≤ 2 ∧
      (∑ r : Fin m, |v t r|) ≤ 1) →
    ∃ s : Fin n → Bool, ∀ k : ℕ, k ≤ n → ∀ r : Fin m,
      |∑ t : Fin n, if t.val < k then
        (if s t then (1:ℝ) else -1) * v t r else 0| ≤ 3 * (2:ℝ)^320

namespace SparseReal
variable {m n : ℕ}

def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_back (s d : Bool) : sgn (s == d) = sgn s * sgn d := by
  cases s <;> cases d <;> norm_num [sgn]

/-- The same index may be used twice exactly when padding by zero.
For a two-point support the larger absolute entry comes first. -/
theorem ordered (hm : 0 < m) (v : Fin m → ℝ)
    (sp : (Finset.univ.filter fun r => v r ≠ 0).card ≤ 2)
    (norm : (∑ r, |v r|) ≤ 1) :
    ∃ i j : Fin m, ∃ x y : ℝ, |y| ≤ |x| ∧ |x| + |y| ≤ 1 ∧ (i = j → y = 0) ∧
      ∀ r, v r = (if r = i then x else 0) + (if r = j then y else 0) := by
  let S := Finset.univ.filter fun r => v r ≠ 0
  have mem (r : Fin m) : r ∈ S ↔ v r ≠ 0 := by simp [S]
  change S.card ≤ 2 at sp
  by_cases two : S.card = 2
  · obtain ⟨i,j,ne,pair⟩ := Finset.card_eq_two.mp two
    have cap : |v i| + |v j| ≤ 1 := by
      have h : (∑ r ∈ ({i,j} : Finset (Fin m)), |v r|) ≤ ∑ r, |v r| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
      rw [Finset.sum_pair ne] at h
      exact h.trans norm
    have rep (r : Fin m) : v r =
        (if r = i then v i else 0) + (if r = j then v j else 0) := by
      by_cases ri : r = i
      · subst r; simp [ne]
      by_cases rj : r = j
      · subst r; simp [ne.symm]
      have z : v r = 0 := by
        by_contra h
        have mr := (mem r).mpr h
        simp [pair,ri,rj] at mr
      simp [ri,rj,z]
    rcases le_total |v j| |v i| with ord|ord
    · exact ⟨i,j,v i,v j,ord,cap,fun h => (ne h).elim,rep⟩
    · exact ⟨j,i,v j,v i,ord,by rwa [add_comm],fun h => (ne h.symm).elim,
        fun r => (rep r).trans (add_comm _ _)⟩
  · obtain ⟨i,sub⟩ : ∃ i : Fin m, ∀ r ∈ S, r = i := by
      by_cases one : S.card = 1
      · obtain ⟨i,eq⟩ := Finset.card_eq_one.mp one
        exact ⟨i,by simp [eq]⟩
      · have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
        exact ⟨⟨0,hm⟩,by simp [empty]⟩
    have bound : |v i| ≤ 1 :=
      (Finset.single_le_sum (f := fun r => |v r|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans norm
    refine ⟨i,i,v i,0,by simp,by simpa using bound,fun _ => rfl,?_⟩
    intro r
    by_cases h : r = i
    · simp [h]
    · have z := not_ne_iff.mp (fun hn => h (sub r ((mem r).mpr hn)))
      simp [h,z]

theorem orient {x y : ℝ} (ord : |y| ≤ |x|) (cap : |x| + |y| ≤ 1) :
    ∃ d : Bool, (0 ≤ sgn d*x ∧ sgn d*x ≤ 1) ∧
      -(1/2) ≤ sgn d*y ∧ sgn d*y ≤ 1/2 := by
  have small : |y| ≤ 1/2 := by linarith
  obtain ⟨lo,hi⟩ := abs_le.mp small
  have big : |x| ≤ 1 := by linarith [abs_nonneg y]
  rcases le_total 0 x with h|h
  · exact ⟨true, by simpa [sgn] using And.intro h ((le_abs_self _).trans big),
      by simpa [sgn] using lo,by simpa [sgn] using hi⟩
  · rw [abs_of_nonpos h] at big
    refine ⟨false,?_,?_,?_⟩ <;> simp only [sgn,Bool.false_eq_true,ite_false,neg_mul,one_mul]
    · exact ⟨neg_nonneg.mpr h,big⟩
    · linarith
    · linarith

/-- The two copies of every original coordinate are disjoint, even
in dimension one. -/
theorem disjoint (i j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd m j := by
  intro e
  have h : i.val = m + j.val := congrArg Fin.val e
  omega

theorem edge (i j : Fin m) (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (lo : -(1/2) ≤ y) (hi : y ≤ 1/2) (pad : i = j → y = 0) :
    ∃ e : Edge (m+m), ∀ r : Fin m,
      2*coord e (Fin.castAdd m r) - coord e (Fin.natAdd m r) =
        (if r = i then x else 0) + (if r = j then y else 0) := by
  have hx' : 0 ≤ x/2 ∧ x/2 ≤ 1/2 := by constructor <;> linarith
  have rev (r t : Fin m) : Fin.natAdd m r ≠ Fin.castAdd m t := (disjoint t r).symm
  by_cases hy : 0 ≤ y
  · refine ⟨⟨Fin.castAdd m i,Fin.natAdd m j,disjoint i j,x/2,y,hx',⟨hy,hi⟩⟩,?_⟩
    intro r
    simp only [coord,Fin.castAdd_inj,Fin.natAdd_inj,disjoint,rev,ite_false]
    split_ifs <;> ring
  · have ne : i ≠ j := fun h => hy (pad h).ge
    have hy' : 0 ≤ -y/2 ∧ -y/2 ≤ 1/2 := by constructor <;> linarith
    refine ⟨⟨Fin.castAdd m i,Fin.castAdd m j,fun h => ne (Fin.castAdd_inj.mp h),
      x/2,-y/2,hx',hy'⟩,?_⟩
    intro r
    simp only [coord,Fin.castAdd_inj,rev,ite_false]
    split_ifs <;> ring

theorem column (hm : 0 < m) (v : Fin m → ℝ)
    (sp : (Finset.univ.filter fun r => v r ≠ 0).card ≤ 2)
    (norm : (∑ r, |v r|) ≤ 1) :
    ∃ (d : Bool) (e : Edge (m+m)), ∀ r : Fin m,
      2*coord e (Fin.castAdd m r) - coord e (Fin.natAdd m r) = sgn d * v r := by
  obtain ⟨i,j,x,y,ord,cap,pad,rep⟩ := ordered hm v sp norm
  obtain ⟨d,hx,lo,hi⟩ := orient ord cap
  obtain ⟨e,proj⟩ := edge i j (sgn d*x) (sgn d*y) hx lo hi (fun h => by rw [pad h,mul_zero])
  refine ⟨d,e,?_⟩
  intro r
  rw [proj,rep,mul_add]
  split_ifs <;> simp

theorem pull (v : Fin n → Fin m → ℝ) (d : Fin n → Bool) (e : Fin n → Edge (m+m))
    (proj : ∀ t, ∀ r : Fin m,
      2*coord (e t) (Fin.castAdd m r) - coord (e t) (Fin.natAdd m r) = sgn (d t) * v t r)
    (s : Fin n → Bool) (k : ℕ) (r : Fin m) :
    (∑ t : Fin n, if t.val < k then sgn (s t == d t) * v t r else 0) =
      2 * block e s 0 k (Fin.castAdd m r) - block e s 0 k (Fin.natAdd m r) := by
  unfold block
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Nat.zero_le,true_and]
  by_cases hk : t.val < k
  · rw [ite_eq_left hk,ite_eq_left hk,ite_eq_left hk,sgn_back,mul_assoc,← proj t r]
    change sgn (s t) * _ = 2 * (sgn (s t) * _) - sgn (s t) * _
    ring
  · simp [hk]

end SparseReal

/-- The one edge signing is chosen only after every column is oriented.
No assumptions on signs, order or the location of nonzero entries. -/
theorem sparse_of_target (h : Target) : SparseTarget := by
  intro m n v hv
  by_cases hm : 0 < m
  · by_cases hn : 1 ≤ n
    · choose d e proj using fun t => SparseReal.column hm (v t) (hv t).1 (hv t).2
      obtain ⟨s,bound,_⟩ := h (m+m) n (by omega) hn e
      refine ⟨fun t => s t == d t,?_⟩
      intro k hk r
      change |∑ t : Fin n, if t.val < k then SparseReal.sgn (s t == d t) * v t r else 0| ≤ _
      rw [SparseReal.pull v d e proj s k r]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have coeff (z : ℝ) : 2*z + z = 3*z := by ring
      exact (add_le_add (mul_le_mul_of_nonneg_left (bound k hk (Fin.castAdd m r))
        (by norm_num : (0:ℝ) ≤ 2)) (bound k hk (Fin.natAdd m r))).trans_eq (coeff _)
    · have eq : n = 0 := by omega
      subst n
      refine ⟨fun _ => true,?_⟩
      intro k hk r
      simp
  · exact ⟨fun _ => true,fun _ _ r => False.elim (hm (Nat.zero_lt_of_lt r.isLt))⟩

end EdgePrefix
