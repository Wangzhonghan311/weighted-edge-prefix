module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace EdgePrefix
structure Edge (m : ℕ) where
  i : Fin m
  j : Fin m
  distinct : i ≠ j
  a : ℝ
  c : ℝ
  ha : 0 ≤ a ∧ a ≤ 1 / 2
  hc : 0 ≤ c ∧ c ≤ 1 / 2

variable {m n : ℕ}

def coord (e : Edge m) (r : Fin m) : ℝ :=
  (if r = e.i then e.a else 0) - (if r = e.j then e.c else 0)

-- Time starts at zero. The half-open block [l,u) includes u-1.
def block (v : Fin n → Edge m) (s : Fin n → Bool) (l u : ℕ) (r : Fin m) : ℝ :=
  ∑ t : Fin n, if l ≤ t.val ∧ t.val < u then
    (if s t then (1 : ℝ) else -1) * coord (v t) r else 0

-- Theorem 1. The same sign function works for both clauses and every row.
def Target : Prop :=
  ∀ (m n : ℕ) (_ : 2 ≤ m) (_ : 1 ≤ n) (v : Fin n → Edge m),
    ∃ s : Fin n → Bool,
      (∀ k : ℕ, k ≤ n → ∀ r : Fin m, |block v s 0 k r| ≤ (2 : ℝ)^320) ∧
      (∀ l u : ℕ, l < u → u ≤ n → ∀ r : Fin m, |block v s l u r| ≤ (2 : ℝ)^321)

-- g(v) ≤ B in witness form; with B ≥ 0 this also bounds positive excess.
def GapTarget : Prop :=
  ∀ (m n : ℕ) (_ : 2 ≤ m) (_ : 1 ≤ n) (v : Fin n → Edge m),
    ∃ s : Fin n → Bool, ∀ l u : ℕ, l < u → u ≤ n →
      ∀ r : Fin m, block v s l u r ≤ (2 : ℝ)^321
end EdgePrefix
