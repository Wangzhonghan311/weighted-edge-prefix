module

public import Proof.RoundSampleBook
public import Proof.RoundSampleSame
public import Proof.Conditional

@[expose] public section

/-! Construct Payment on the actual VisitSplit tables. This separates the
deterministic obligations from the sampling and the round-series algebra. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 2200000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {pick : Ends v p L → Ends v p L}
variable (r : VisitSplit.Plan u) (s : Finset (Ends v p L))
variable {D F J X S C : Type}

def SameOK (a : ℕ → Diagonal D F J X S C ℝ) : Prop :=
  ∀ i ∈ r.ids, DiagOK (a i) ((book r s).invU i) (RealTree.budget p L r.B)
    ((book r s).g i) ∧ r.diagonal s i ≤ (a i).heavy + (a i).light

theorem some_sample (d : Draw S ℝ) (h : tot d.samples d.prob = 1) : Nonempty S := by
  cases eq : d.samples with
  | nil => rw [eq,Cross.nil] at h; exact (zero_ne_one h).elim
  | cons t _ => exact ⟨t⟩

/-- One payment object, with no assumptions on the type used for
diagonal random outcomes. Both original marginal draws stay intact. -/
def payment (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (tr : MixedGeometry r s C) (a : ℕ → Diagonal D F J X S C ℝ)
    (same : SameOK r s a) : Payment n (Active p L) (RealTree.budget p L r.B) (Zmarks u s) := by
  let O := Outcome (Event (Active p L))
  let dummy : O := ([],0)
  let initial : S := Classical.choice (some_sample (a 0).d
    (same 0 (r.mem_ids.mpr (Nat.zero_le _))).1.one)
  let left : S → S × O := fun t => (t,dummy)
  let right : O → S × O := fun t => (initial,t)
  exact {
    I := ℕ
    E := Event (Active p L)
    A := Atom (Active p L)
    M₀ := D
    F := F
    J := J
    X := X
    S₀ := S × O
    C := C
    b := book r s
    ids := r.ids
    a := fun i => changeDiag left Prod.fst (a i)
    tables := r.tables s
    draws := fun i j => recode right Prod.snd (off r s i j).draw
    pieces := fun i j t => mixedPieces r s tr i j t.2
    medium := r.medium s
    later := later r s
    diag := fun i hi => diag_recode left Prod.fst (fun _ => rfl) (same i hi).1
    mixed := fun i hi j hj => off_recode right Prod.snd (fun _ => rfl) (mixed r s tr i hi j hj)
    history := r.histories s
    rank := fun _ _ => rfl
    inverse := fun _ _ => rfl
    order := r.order s
    mid := fun _ hi => SameCharge.medium_table r sel hi
    covers := by
      have h := Cross.mono r.ids (fun i hi => (same i hi).2)
      exact (r.covers s).le.trans (add_le_add_left (add_le_add_right h _) _)
  }

theorem realized (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (tr : MixedGeometry r s C) (a : ℕ → Diagonal D F J X S C ℝ)
    (same : SameOK r s a) :
    let q := payment r s sel tr a same
    ∀ i ∈ q.ids, ∃ k ≤ r.last, ∃ vs,
       q.tables i = table (bounded u) r.B r.b r.tests k vs :=
  r.tables_real s

theorem paid_marks (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (tr : MixedGeometry r s C) (a : ℕ → Diagonal D F J X S C ℝ)
    (same : SameOK r s a) :
    Zmarks u s ≤ 2^232 * RealTree.budget p L r.B :=
  (payment r s sel tr a same).bound (W_pos r) (fun i _ => r.budget_eq s i)

end RoundSample
end
