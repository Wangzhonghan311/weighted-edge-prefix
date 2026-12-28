module

public import Proof.RoundSampleOff
public import Proof.RoundSampleJoin
public import Proof.SameChargeMedium

@[expose] public section

/-! Assemble the actual mixed entries of the round book. The sole
geometric obligation here concerns nonempty assignments in an eligible
pair. Empty pairs and empty hits need no inputs. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 1700000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}
variable (r : VisitSplit.Plan u) (s : Finset (Ends v p L)) {C : Type}

def book : Book ℕ (Event (Active p L)) (Atom (Active p L)) ℝ where
  g i := (r.tables s i).data.g
  invU i := 1 / ((r.tables s i).U:ℝ)
  slots i j := if i < j then 1 else 0
  marks := r.mixed s
  caught := caught r s
  Y i j := AltGrid.Y (r.tables s j) i
  labels j := (r.tables s j).data.ledger
  events j := (r.tables s j).data.events
  atoms j := (r.tables s j).data.atoms

theorem rank_eq (i : ℕ) : (r.tables s i).data.g = G (r.tests i).T := by
  change G (r.tests (min i i)).T = _
  rw [min_self]

theorem later (i : ℕ) (hi : i ∈ r.ids) :
    tot r.ids ((book r s).slots i) ≤ (book r s).g i := by
  rw [r.ids_sum]
  change (∑ j ∈ r.ids.toFinset, if i < j then (1:ℝ) else 0) ≤ ((r.tables s i).data.g:ℝ)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,rank_eq]
  have bd : (r.ids.toFinset.filter (fun j => i < j)).card ≤ (Finset.range (r.last-i)).card := by
    apply Finset.card_le_card_of_injOn (fun j => j-(i+1))
    · intro j hj
      obtain ⟨h,gt⟩ := Finset.mem_filter.mp hj
      have le := r.mem_ids.mp (List.mem_toFinset.mp h)
      exact Finset.mem_range.mpr (show j - (i + 1) < r.last - i by omega)
    · intro j hj k hk eq
      have jl := (Finset.mem_filter.mp hj).2
      have kl := (Finset.mem_filter.mp hk).2
      dsimp at eq
      omega
  rw [Finset.card_range] at bd
  have space := r.g_spacing (r.mem_ids.mp hi) le_rfl
  exact_mod_cast bd.trans ((Nat.le_add_left _ _).trans space)

theorem g_pos (i : ℕ) :
    (1:ℝ) ≤ (book r s).g i := by
  change (1:ℝ) ≤ ((r.tables s i).data.g:ℝ)
  rw [rank_eq]
  exact_mod_cast (show 1 ≤ G (r.tests i).T by unfold G; omega)

theorem W_pos : 0 ≤ RealTree.budget p L r.B :=
  (RealTree.budget_bound p L r.B r.scales.top r.scales.cap).1

/-- A deterministic obligation on nonempty mixed subfamilies. -/
def MixedGeometry (C : Type) : Prop :=
  ∀ i j, (r.mixSet s i j).Nonempty →
    (off r s i j).Geometric C ((book r s).g i) ((book r s).invU i)
      (RealTree.budget p L r.B)

theorem mixed_pieces (tr : MixedGeometry r s C) (i j : ℕ)
    (hi : i ∈ r.ids) (hj : j ∈ r.ids) :
    ∃ f : List (Event (Active p L)) → Pieces C ℝ,
      OffOK (AltGrid.priced (book r s) (r.tables s)) i j (RealTree.budget p L r.B)
        (off r s i j).draw (fun t => f t.1) := by
  let a := off r s i j
  have ne : a.marks ≠ [] → (r.mixSet s i j).Nonempty := by
    intro h
    exact Finset.nonempty_iff_ne_empty.mpr (fun eq => h (by simp [a,off,eq]))
  have hu : (1:ℝ) ≤ (r.tables s i).U := by exact_mod_cast Upos (r.histories s i hi)
  have ha : 0 ≤ (book r s).slots i j := by
    change (0:ℝ) ≤ if i < j then 1 else 0
    split <;> norm_num
  have hon : a.marks ≠ [] → (book r s).slots i j = 1 := by
    intro h
    obtain ⟨x,hx⟩ := ne h
    exact ite_eq_left (r.mix_order s hx).1
  obtain ⟨f,hf⟩ := a.pieces (C := C) hu (g_pos r s i) (W_pos r) ha
    (Finset.nodup_toList _) (AltGrid.pair_nd _ _) hon (fun h => tr i j (ne h))
  exact ⟨f,offOK r s i j (book r s) _ f (r.mem_ids.mp hj) rfl rfl hf⟩

def mixedPieces (tr : MixedGeometry r s C) (i j : ℕ) (t : Outcome (Event (Active p L))) :
    Pieces C ℝ :=
  if h : i ∈ r.ids ∧ j ∈ r.ids then (mixed_pieces r s tr i j h.1 h.2).choose t.1
  else emptyPieces C ((r.tables s i).U:ℝ)

theorem mixed (tr : MixedGeometry r s C) (i : ℕ) (hi : i ∈ r.ids) (j : ℕ) (hj : j ∈ r.ids) :
    OffOK (AltGrid.priced (book r s) (r.tables s)) i j (RealTree.budget p L r.B)
      (off r s i j).draw (mixedPieces r s tr i j) := by
  have eq : mixedPieces r s tr i j =
      fun t => (mixed_pieces r s tr i j hi hj).choose t.1 := by
    funext t
    simp only [mixedPieces,dite_eq_left (And.intro hi hj)]
  rw [eq]
  exact (mixed_pieces r s tr i j hi hj).choose_spec

end RoundSample
end
