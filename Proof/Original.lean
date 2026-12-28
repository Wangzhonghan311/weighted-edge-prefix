module

public import Proof.Main

@[expose] public section

/- Direct restatement with one-based column numbers, closed intervals,
   explicit signs and explicit coordinate entries, independent of
   EdgePrefix's input structures and abbreviations in its statement. -/
namespace EdgePrefix

theorem original (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (i j : Fin n → Fin m) (a c : Fin n → ℝ)
    (distinct : ∀ t, i t ≠ j t)
    (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1 / 2)
    (hc : ∀ t, 0 ≤ c t ∧ c t ≤ 1 / 2) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = -1 ∨ ε t = 1) ∧
      (∀ k : ℕ, k ≤ n → ∀ r : Fin m,
        |∑ t : Fin n with t.val + 1 ≤ k,
          ε t * ((if r = i t then a t else 0) - (if r = j t then c t else 0))|
          ≤ (2 : ℝ)^320) ∧
      (∀ l u : ℕ, 1 ≤ l → l ≤ u → u ≤ n → ∀ r : Fin m,
        |∑ t : Fin n with l ≤ t.val + 1 ∧ t.val + 1 ≤ u,
          ε t * ((if r = i t then a t else 0) - (if r = j t then c t else 0))|
          ≤ (2 : ℝ)^321) := by
  let v : Fin n → Edge m := fun t => ⟨i t,j t,distinct t,a t,c t,ha t,hc t⟩
  obtain ⟨s,hp,hi⟩ := main m n hm hn v
  refine ⟨fun t => if s t then 1 else -1, ?_, ?_, ?_⟩
  · intro t
    cases h : s t <;> simp [h]
  · intro k hk r
    rw [Finset.sum_filter]
    simpa only [block,coord,v,Nat.zero_le,true_and,Nat.lt_iff_add_one_le] using hp k hk r
  · intro l u hl hlu hu r
    rw [Finset.sum_filter]
    have lower (t : Fin n) : l - 1 ≤ t.val ↔ l ≤ t.val + 1 := by omega
    simpa only [block,coord,v,lower,Nat.lt_iff_add_one_le] using
      hi (l-1) u (by omega) hu r

end EdgePrefix
