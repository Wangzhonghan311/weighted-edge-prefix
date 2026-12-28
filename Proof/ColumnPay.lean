module

public import Proof.MinColumn
public import Proof.RankChoice

@[expose] public section

noncomputable section
namespace BadColumns
open scoped Classical
open StaticGeom
set_option maxHeartbeats 1800000
variable {E : Type} [Fintype E] {n : ℕ}

def matrix (l r : Fin n → E) (a b : Fin n → ℝ) : Matrix E (Fin n) ℝ :=
  Matrix.of fun i t => max (a t) (b t) * incidence l r i t

theorem full_count (l r : Fin n → E) (a b : Fin n → ℝ)
    (ha : ∀ t, 1/16 ≤ a t ∧ a t ≤ 1/2) (hb : ∀ t, 1/16 ≤ b t ∧ b t ≤ 1/2) :
    (Finset.univ.filter (badAt (matrix l r a b))).card ≤ 2^40 * Fintype.card E := by
  apply RankChoice.bad_count l r (fun t => max (a t) (b t))
  · exact fun t => ⟨(ha t).1.trans (le_max_left _ _),max_le (ha t).2 (hb t).2⟩
  · intro J inst k A
    simpa only [Fintype.card_fin] using gram_amgm A

def sizes (l r : Fin n → E) (a b : Fin n → ℝ) (e : E) :=
  Real.sqrt (∑ t, (residual l r a b e t)^2)

theorem all_tests (l r : Fin n → E) (a b : Fin n → ℝ)
    (ha : ∀ t, 1/16 ≤ a t ∧ a t ≤ 1/2) (hb : ∀ t, 1/16 ≤ b t ∧ b t ≤ 1/2)
    (F : ℝ → ℝ) (hf : ∀ v, 0 ≤ F v)
    (analytic : ∀ (k : ℕ) (A : (Fin k ⊕ Fin n ⊕ E) → Fin k → ℝ),
      Admissible A → TranslationEstimates (smooth A F)) :
    ∃ (k : ℕ) (g : Fin k → Fin n), StrictMono g ∧ n ≤ k + 2^40 * Fintype.card E ∧
      ∃ u, Payoff g (matrix l r a b) (residual l r a b) (sizes l r a b) u := by
  let C := matrix l r a b
  let S := Finset.univ.filter (fun t => ¬badAt C t)
  let g := S.orderEmbOfFin rfl
  have hg : StrictMono g := g.strictMono
  have hn : n ≤ S.card + 2^40 * Fintype.card E := by
    have eq : (Finset.univ.filter (badAt C)).card + S.card = n := by
      simpa only [Fintype.card_fin,Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s:=Finset.univ) (badAt C)
    have cnt : (Finset.univ.filter (badAt C)).card ≤ 2^40 * Fintype.card E :=
      full_count l r a b ha hb
    omega
  have ok (i : Fin S.card) : ¬badAt C (g i) := (Finset.mem_filter.mp
    (S.orderEmbOfFin_mem rfl i)).2
  obtain ⟨U,tri,orth,cols,cu⟩ := buildU C g hg ok
  exact ⟨S.card,g,hg,hn, terminal_tests hg tri orth cols C cu l r a b
    (fun e => Real.sqrt_nonneg _) (fun e => (Real.sq_sqrt
      (Finset.sum_nonneg fun t _ => sq_nonneg (residual l r a b e t))).symm)
    F hf (analytic S.card)⟩
end BadColumns
