module

public import Proof.Spec

@[expose] public section

namespace EdgePrefix
def PrefixTarget : Prop :=
  ∀ (m n : ℕ) (_ : 2 ≤ m) (_ : 1 ≤ n) (v : Fin n → Edge m),
    ∃ s : Fin n → Bool, ∀ k : ℕ, k ≤ n → ∀ r : Fin m, |block v s 0 k r| ≤ (2 : ℝ)^320

theorem blockDiff {m n : ℕ} (v : Fin n → Edge m) (s : Fin n → Bool)
    (l u : ℕ) (h : l ≤ u) (r : Fin m) :
    block v s l u r = block v s 0 u r - block v s 0 l r := by
  unfold block
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h1 : t.val < l
  · simp [Nat.not_le.mpr h1, Nat.lt_of_lt_of_le h1 h, h1]
  · simp [Nat.le_of_not_lt h1,h1]

theorem intervals (p : PrefixTarget) : Target := by
  intro m n hm hn v
  obtain ⟨s,hs⟩ := p m n hm hn v
  refine ⟨s, hs, ?_⟩
  intro l u hlu hu r
  rw [blockDiff v s l u (Nat.le_of_lt hlu) r]
  have hl := hs l (Nat.le_trans (Nat.le_of_lt hlu) hu) r
  have ht := hs u hu r
  have h := abs_sub (block v s 0 u r) (block v s 0 l r)
  rw [show (321:ℕ) = 320 + 1 from rfl, pow_succ, mul_two]
  exact le_trans h (add_le_add ht hl)

theorem gap (p : Target) : GapTarget := by
  intro m n hm hn v
  obtain ⟨s,_,h⟩ := p m n hm hn v
  exact ⟨s,fun l u hlu hu r => le_trans (le_abs_self _) (h l u hlu hu r)⟩
end EdgePrefix
