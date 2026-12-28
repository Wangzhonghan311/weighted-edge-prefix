module

public import Proof.ColumnPay

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree.SiblingPay
open scoped Classical
open BadColumns StaticGeom
set_option maxHeartbeats 1800000

/-- The discrete branching statement alone suffices. -/
def Analysis : Prop :=
  ∀ (R : Type) [Fintype R] (j : ℕ) (A : R → Fin j → ℝ),
    StaticGeom.Admissible A → ∃ y, StaticGeom.Plan (StaticGeom.Within A 1280) y

variable {E : Type} [Fintype E] {n : ℕ}

omit [Fintype E] in
theorem sizes_sq (l r : Fin n → E) (a b : Fin n → ℝ) (e : E) :
    ∑ t, (StaticGeom.residual l r a b e t)^2 = (sizes l r a b e)^2 :=
  (Real.sq_sqrt (Finset.sum_nonneg fun t _ =>
    sq_nonneg (StaticGeom.residual l r a b e t))).symm

/-- Bad column extraction and orthogonal elimination, using a discrete plan. -/
theorem discrete_tests (H : Analysis) (l r : Fin n → E) (a b : Fin n → ℝ)
    (ha : ∀ t, 1/16 ≤ a t ∧ a t ≤ 1/2) (hb : ∀ t, 1/16 ≤ b t ∧ b t ≤ 1/2) :
    ∃ (k : ℕ) (g : Fin k → Fin n), StrictMono g ∧ n ≤ k + 2^40 * Fintype.card E ∧
      ∃ u, Payoff g (matrix l r a b) (StaticGeom.residual l r a b) (sizes l r a b) u := by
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
  have norm := sizes_sq l r a b
  have zero : ∀ e, sizes l r a b e = 0 → ∀ t, StaticGeom.residual l r a b e t = 0 := by
    intro e he t
    have h := Finset.single_le_sum (f := fun j => (StaticGeom.residual l r a b e j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
    rw [norm, he] at h
    nlinarith
  obtain ⟨y,hy⟩ := H _ _ _ (tests_admissible hg tri orth cols norm (residual_disjoint l r a b))
  exact ⟨S.card,g,hg,hn,_,payoff_of_plan hg tri C cu (fun _ => Real.sqrt_nonneg _) zero hy⟩

end EdgePrefix.RealTree.SiblingPay
