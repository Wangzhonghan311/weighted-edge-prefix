import TreePrice
noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ}

def weight (t : ℕ) (c : Child n) (a : ℝ) : ℝ := if c.1.1.val = t then |a| else 0
def row (p : Price m n) (i : Fin m) (t : ℕ) :=
  ∑ c, weight t c (p (c,i))
def down (p : Price m n) (i : Fin m) (t : ℕ) :=
  ∑ c : Child n, weight t c (project p (c,i))
def debit (p : Price m n) (i : Fin m) (t : ℕ) :=
  ∑ c : Child n, weight t c (p (c,i) - project p (c,i))
def rowCost (p : Price m n) (i : Fin m) := ∑ t ∈ Finset.range n, debit p i t

theorem predecessor {c k : Child n} (eq : parent c.1 = some k) :
    c.1.1.val = k.1.1.val+1 := by
  have len : (List.ofFn c.1.2).length = c.1.1.val := List.length_ofFn
  unfold parent at eq
  cases he : List.ofFn c.1.2 with
  | nil => rw [he] at eq; simp [previous] at eq
  | cons b l =>
    rw [he] at eq len
    simp only [previous] at eq
    split at eq
    · next hl =>
      have key := Option.some.inj eq
      rw [← key]
      simpa [hist] using len.symm
    · contradiction

theorem last_drop (p : Price m n) (i : Fin m) (k : Child n) (h : k.1.1.val + 1 = n) :
    project p (k,i) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  split
  · next eq =>
    have hp : c.1.1.val = k.1.1.val + 1 := predecessor (k:=k) eq
    omega
  · rfl

theorem contract (p : Price m n) (i : Fin m) (t : ℕ) :
    down p i t ≤ row p i (t+1) := by
  let pay (k c : Child n) : ℝ :=
    if parent c.1 = some k then weight (t+1) c (p (c,i)) else 0
  have h (k : Child n) : weight t k (project p (k,i)) ≤ ∑ c, pay k c := by
    unfold weight project
    split
    · next hk =>
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply Finset.sum_le_sum
      intro c _
      by_cases e : parent c.1 = some k
      · have hd := (predecessor e).trans (congrArg Nat.succ hk)
        simp [pay,e,weight,hd]
      · simp [pay,e]
    · exact Finset.sum_nonneg fun c _ => by unfold pay weight; split_ifs <;> simp
  apply le_trans (Finset.sum_le_sum fun k _ => h k)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro c _
  cases eq : parent c.1 with
  | none => simp [pay, eq, weight]; split <;> simp
  | some k => simp [pay,eq]

theorem change (p : Price m n) (i : Fin m) (t : ℕ) :
    row p i t ≤ debit p i t + down p i t := by
  unfold row debit down
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  unfold weight
  split
  · have hh := abs_add_le (p (c,i) - project p (c,i)) (project p (c,i))
    simpa using hh
  · simp

theorem at_end (p : Price m n) (i : Fin m) : row p i n = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  simp [weight, Nat.ne_of_lt c.1.1.isLt]

theorem debit_pos (p : Price m n) (i : Fin m) (t : ℕ) : 0 ≤ debit p i t :=
  Finset.sum_nonneg fun _ _ => by unfold weight; split <;> simp

theorem row_pos (p : Price m n) (i : Fin m) (t : ℕ) : 0 ≤ row p i t :=
  Finset.sum_nonneg fun _ _ => by unfold weight; split <;> simp

theorem total (p : Price m n) : ∑ i, rowCost p i = M p := by
  unfold rowCost debit M
  rw [Fintype.sum_prod_type,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
       (f:=fun (c : Child n) i => |p (c,i) - project p (c,i)|)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [weight, c.1.1.isLt]

#print axioms contract
#print axioms total
end EdgePrefix.RealTree
namespace EdgePrefix.RealTree
variable {m n : ℕ}
theorem collapse (x : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (x (t+1) - x t) = x N - x 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih]; ring

-- A projection loss at the first price is bounded by that whole price.
theorem losses (p : Price m n) (i : Fin m) :
    row p i 0 + ∑ t ∈ Finset.range n, (row p i (t+1) - down p i t) ≤ rowCost p i := by
  have h : ∀ t, row p i (t+1) - down p i t ≤
      (row p i (t+1) - row p i t) + debit p i t := by
    intro t
    linarith only [change p i t]
  have h1 := Finset.sum_le_sum (s:=Finset.range n) fun t _ => h t
  rw [Finset.sum_add_distrib,collapse, at_end] at h1
  unfold rowCost
  linarith

theorem variation (p : Price m n) (i : Fin m) :
    ∑ t ∈ Finset.range n, |row p i (t+1) - row p i t| ≤ 2 * rowCost p i := by
  have h : ∀ t, |row p i (t+1) - row p i t| ≤
      (row p i (t+1) - row p i t) + 2 * debit p i t := by
    intro t
    apply abs_le.mpr
    constructor <;> linarith only [change p i t, contract p i t, debit_pos p i t]
  have h1 := Finset.sum_le_sum (s:=Finset.range n) fun t _ => h t
  rw [Finset.sum_add_distrib,collapse,at_end,← Finset.mul_sum] at h1
  unfold rowCost
  linarith [row_pos p i 0]

theorem row_le (p : Price m n) (i : Fin m) (t : ℕ) (ht : t ≤ n) :
    row p i t ≤ rowCost p i := by
  have h : ∀ k, t ≤ k → row p i t ≤ (∑ j ∈ Finset.range k, debit p i j) + row p i k := by
    intro k hl
    induction hl with
    | refl => exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => debit_pos _ _ _)
    | @step j hj ih =>
      rw [Finset.sum_range_succ]
      linarith [contract p i j,change p i j]
  simpa [at_end,rowCost] using h n ht

theorem mass_nonneg (p : Price m n) : 0 ≤ M p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem row_global (p : Price m n) (i : Fin m) (t : ℕ) (ht : t ≤ n) :
    row p i t ≤ M p := by
  apply le_trans (row_le p i t ht)
  rw [← total]
  exact Finset.single_le_sum (f:=rowCost p)
    (fun i _ => Finset.sum_nonneg fun _ _ => debit_pos _ _ _) (Finset.mem_univ i)

theorem layerExpression (p : Price m n) (i : Fin m) (t : Fin n) :
    row p i t.val =
    ∑ h : Fin t.val → Bool, (|p ((⟨t,h⟩,true),i)| + |p ((⟨t,h⟩,false),i)|) := by
  unfold row
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [Finset.sum_eq_single t]
  · simp [weight]
  · intro u _ ne
    have neq : u.val ≠ t.val := fun e => ne (Fin.ext e)
    simp [weight,neq]
  · simp

theorem jump_le (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :
    d v p t ≤ (v t).a * row p (v t).i t.val + (v t).c * row p (v t).j t.val := by
  rw [layerExpression,layerExpression,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  unfold jump q
  have hp := abs_sub ( (v t).a * p ((⟨t,h⟩,true),(v t).i)) ((v t).c * p ((⟨t,h⟩,true),(v t).j))
  have hn := abs_sub ( (v t).a * p ((⟨t,h⟩,false),(v t).i)) ((v t).c * p ((⟨t,h⟩,false),(v t).j))
  apply le_trans (abs_sub _ _)
  simp only [abs_mul,abs_of_nonneg (v t).ha.1,abs_of_nonneg (v t).hc.1] at hp hn
  dsimp only
  linarith

theorem level_bound (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :
    d v p t ≤ M p := by
  have hh (i : Fin m) (a : ℝ) (ha : a ≤ 1/2) :
      a * row p i t.val ≤ (1/2) * M p :=
    mul_le_mul ha (row_global p i _ t.isLt.le) (row_pos _ _ _) (by norm_num)
  linarith only [jump_le v p t, hh (v t).i _ (v t).ha.2, hh (v t).j _ (v t).hc.2]

theorem basic_bound (v : Fin n → Edge m) (p : Price m n) : S v p ≤ n*M p := by
  have h : S v p ≤ ∑ _t : Fin n, M p := by
    apply Finset.sum_le_sum
    intro t _
    unfold profit
    split
    · exact level_bound v p t
    · exact mass_nonneg p
  simpa using h
#print axioms losses
#print axioms variation
#print axioms basic_bound
end EdgePrefix.RealTree

namespace EdgePrefix.RealTree
variable {m n : ℕ}
theorem of_zero (v : Fin n → Edge m) (p : Price m n) (h : M p = 0) :
    S v p ≤ bound*M p := by
  have b := basic_bound v p
  simpa [h] using b

theorem finite_range (v : Fin n → Edge m) (small : (n:ℝ) ≤ bound) :
    ∃ s : Fin n → Bool,
      (∀ k : ℕ, k ≤ n → ∀ r : Fin m, |block v s 0 k r| ≤ (2 : ℝ)^320) ∧
      (∀ l u : ℕ, l < u → u ≤ n → ∀ r : Fin m, |block v s l u r| ≤ (2 : ℝ)^321) := by
  have tr := feasible v (fun p => le_trans (basic_bound v p)
    (mul_le_mul_of_nonneg_right small (mass_nonneg p)))
  obtain ⟨w,hw,good,_⟩ := Signing.oneSigning (1/2:ℝ) (by norm_num) tr
  obtain ⟨s,same⟩ := fixed v w hw
  have hs : ∀ k : ℕ, k ≤ n → ∀ r : Fin m, |block v s 0 k r| ≤ (2:ℝ)^320 := by
    intro k hk r
    rw [same k hk r,abs_le]
    exact good _ _ (List.take_append_drop k w).symm r
  refine ⟨s,hs,?_⟩
  intro l u hl hu r
  rw [blockDiff v s l u hl.le r]
  apply le_trans (abs_sub _ _)
  rw [show (321:ℕ) = 320+1 from rfl, pow_succ,mul_two]
  exact add_le_add (hs u hu r) (hs l (hl.le.trans hu) r)
#print axioms finite_range
end EdgePrefix.RealTree
