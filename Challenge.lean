module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # A constant bound for two-sparse prefix discrepancy

For an ordered, finite sequence of real columns, can the same signing keep
every prefix bounded in every row, independently of length and dimension?
The second statement answers Conjecture 4 of Bansal, Rohwedder and Svensson
(arXiv:2202.02217v1). The first also bounds every nonempty interval in the
weighted-edge case. The proof is existential. No algorithm or scheduling
result is asserted here. See Wang, DOI 10.5281/zenodo.25709439, Theorem 1
and Corollary 2 for the corresponding statements and proof.
-/
namespace EdgePrefix

/-- Oppositely oriented endpoints with independent real weights in [0, 1/2].
One real sign per column works for all rows, prefixes and closed intervals. -/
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
          ≤ (2 : ℝ)^321) := by sorry

/-- Arbitrary real columns with at most two nonzero entries and l1 norm at
most one. A Boolean represents the sign +1 or -1. Time is zero based here,
so t.val < k selects exactly the first k columns. Empty inputs are allowed. -/
theorem sparseBound : ∀ (m n : ℕ) (v : Fin n → Fin m → ℝ),
    (∀ t : Fin n, (Finset.univ.filter (fun r : Fin m => v t r ≠ 0)).card ≤ 2 ∧
      (∑ r : Fin m, |v t r|) ≤ 1) →
    ∃ s : Fin n → Bool, ∀ k : ℕ, k ≤ n → ∀ r : Fin m,
      |∑ t : Fin n, if t.val < k then
        (if s t then (1:ℝ) else -1) * v t r else 0| ≤ 3 * (2:ℝ)^320 := by sorry

end EdgePrefix
