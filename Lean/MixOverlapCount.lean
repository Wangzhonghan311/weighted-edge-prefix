import AltGrid
import HitSliceParams
noncomputable section
namespace MixOverlap
open GridGeom
open scoped Classical
set_option maxHeartbeats 1200000

/-- The list tally counts distinct labels when the input assignment is deduplicated. -/
theorem tally_card {E : Type} [DecidableEq E] (xs : List E) (nd : xs.Nodup) (P : E → Prop) :
    (CutGeom.tally xs P : ℝ) = ((xs.toFinset.filter P).card : ℝ) := by
  have eq (l : List E) (f : E → ℝ) : Cross.tot l f = (l.map f).sum := by
    induction l with
    | nil => simp
    | cons a l ih => rw [Cross.cons,List.map_cons,List.sum_cons,ih]
  rw [CutGeom.tally,eq,← List.sum_toFinset _ nd]
  unfold Height.takeIf
  exact Finset.sum_boole _ _

variable {n : ℕ} {R : Type} [Fintype R] {p : Table n R}

/-- At a fixed real scale choose the exponent from any counted event.
If the scale is absent the set is empty, and no exponent is required. -/
theorem card (h : p.History) (i : ℕ) (l : R) (y z : ℝ)
    (S : Finset (Event R))
    (cover : ∀ e ∈ S, e ∈ AltGrid.pair p i ∧ e.row = l ∧ p.data.B e.n = y ∧
      AltGrid.supports p e z) :
    S.card ≤ 1 + ⌈4*(D (p.T i))^2⌉₊ := by
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha⟩ := ne
    have hy := (cover a ha).2.2.1
    apply le_trans _ (AltGrid.overlap h i l a.n z)
    apply Finset.card_le_card
    intro e he
    obtain ⟨mem,row,sc,sup⟩ := cover e he
    have en : e.n = a.n := dy_inj h.base (sc.trans hy.symm)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,row,en,sup⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.card_empty]
    exact Nat.zero_le _

theorem sharp (h : p.History) (i : ℕ) (l : R) (y z : ℝ)
    (xs : List (Event R)) (nd : xs.Nodup) (P : Event R → Prop)
    (cover : ∀ e ∈ xs, P e → e ∈ AltGrid.pair p i ∧ e.row = l ∧ p.data.B e.n = y ∧
      AltGrid.supports p e z) :
    (CutGeom.tally xs P : ℝ) ≤ ((1 + ⌈4*(D (p.T i))^2⌉₊ : ℕ) : ℝ) := by
  rw [tally_card _ nd]
  apply Nat.cast_le.mpr
  apply card h i l y z
  intro e he
  obtain ⟨mem,ok⟩ := Finset.mem_filter.mp he
  exact cover e (List.mem_toFinset.mp mem) ok

theorem within_limit {H : ℝ} (big : 1 ≤ H) :
    ((1 + ⌈4*H⌉₊ : ℕ) : ℝ) ≤ HitSlice.limit H := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 4*H by linarith only [big])
  push_cast
  unfold HitSlice.limit
  linarith only [h,big]

#print axioms tally_card
#print axioms sharp
#print axioms within_limit
end MixOverlap
