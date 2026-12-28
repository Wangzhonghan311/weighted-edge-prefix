module

public import Proof.Observe
public import Proof.AltGrid

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
open Rounds GridGeom Cross
open scoped Classical
set_option maxHeartbeats 1800000

/-- Unproved construction obligations. The table and all multiplicities
are shared by the diagonal and off-diagonal inequalities. -/
structure Payment (n : ℕ) (H : Type) [Fintype H] (W Z : ℝ) where
  I : Type
  E : Type
  A : Type
  M₀ : Type
  F : Type
  J : Type
  X : Type
  S₀ : Type
  C : Type
  b : Book I E A ℝ
  ids : List I
  a : I → Diagonal M₀ F J X S₀ C ℝ
  tables : I → Table n H
  draws : I → I → Draw S₀ ℝ
  pieces : I → I → S₀ → Pieces C ℝ
  medium : I → ℝ
  later : ∀ i ∈ ids, tot ids (b.slots i) ≤ b.g i
  diag : ∀ i ∈ ids, DiagOK (a i) (b.invU i) W (b.g i)
  mixed : ∀ i ∈ ids, ∀ j ∈ ids, OffOK (AltGrid.priced b tables) i j W (draws i j) (pieces i j)
  history : ∀ j ∈ ids, (tables j).History
  rank : ∀ j ∈ ids, b.g j = ((tables j).data.g : ℝ)
  inverse : ∀ j ∈ ids, b.invU j = 1 / ((tables j).U : ℝ)
  order : ids.Pairwise (fun i j => (tables i).bin < (tables j).bin)
  mid : ∀ i ∈ ids, medium i ≤ 2^126*W*Rounds.scale b i
  covers : Z ≤ tot ids medium + tot ids (fun i => (a i).heavy+(a i).light) +
    tot ids (fun i => tot ids (b.marks i))

theorem Payment.bound {n : ℕ} {H : Type} [Fintype H] {W Z : ℝ} (q : Payment n H W Z)
    (hw : 0 ≤ W)
    (weights : ∀ i ∈ q.ids, (q.tables i).W = W) : Z ≤ 2^232*W :=
  q.covers.trans (AltGrid.core q.b q.ids W q.a q.tables q.draws q.pieces hw q.later
    q.diag q.mixed q.history weights q.rank q.inverse q.order q.medium q.mid)

variable {m n : ℕ} {v : Fin n → Edge m} {p : Price m n} {L B Z : ℝ}

theorem paid (hb : 0 < B) (hl : B ≤ L)
    (static : (∑ t : Slice v p L, d v p t.val) ≤ 2^63*Z)
    (book : Payment n (↥(active p L)) (budget p L B) Z)
    (weights : ∀ i ∈ book.ids, (book.tables i).W = budget p L B) :
    (∑ t, clean v p L t) ≤ 2^296*M p := by
  obtain ⟨nn,bd⟩ := budget_bound p L B hb hl
  rw [clean_sum]
  calc
    _ ≤ 2^63 * Z := static
    _ ≤ 2^63 * (2^232 * (2 * M p)) := mul_le_mul_of_nonneg_left
      ((book.bound nn weights).trans (mul_le_mul_of_nonneg_left bd (by positivity))) (by positivity)
    _ = 2^296 * M p := by
      rw [show (296:ℕ) = 63+(232+1) from rfl,pow_add,pow_succ _ 232]
      simp only [mul_assoc]
end EdgePrefix.RealTree
