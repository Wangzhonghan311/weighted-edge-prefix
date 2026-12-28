import RoundSamplePayment
import SameChargeTime
import ClockPathBoards

/-! From the actual stopping rule and the certified double-visit boards
to the diagonal in Payment. Only cell geometry and deterministic transfers
are left here. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 2000000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {pick : Ends v p L → Ends v p L}
variable {E C : Type}

abbrev Diag (n : ℕ) (L : ℝ) (E C : Type) :=
  Diagonal (ShiftGeom.Mark (MetricGeom.Ball n L)) ℕ ℕ (MetricGeom.Ball n L) (Outcome E) C ℝ

/-- The primitive part of a grid key. Its payment family is fixed by
the actual winning rows, with no freedom to select additional users. -/
structure Keys (u : UnitGroup v p L) (E : Type) where
  key : Ends v p L → Active p L → E
  row : E → Active p L
  price : E → ℝ

variable (q : SameCharge.Stage u) (s : Finset (Ends v p L))

def light := s.filter q.Light
def heavy := (q.r.sameSet s q.i).filter (fun x => q.U ≤ 2*(q.twice x).card)

theorem partition :
    q.r.diagonal s q.i = Zmarks u (heavy q s) + Zmarks u (light q s) := by
  unfold VisitSplit.Plan.diagonal Zmarks heavy light VisitSplit.Plan.sameSet
  rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : q.r.Same x ∧ q.r.first x = q.i
  · by_cases k : q.U ≤ 2*(q.twice x).card
    · simp [SameCharge.Stage.Light,h,k,not_lt_of_ge k]
    · simp [SameCharge.Stage.Light,h,k,lt_of_not_ge k]
  · simp [SameCharge.Stage.Light,h]

theorem boards (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    ∃ rs : List (ClockPath.PhysicalRow n L),
      (∀ t ∈ rs, Double.Certified (1/2^72) (G q.T:ℝ) t) ∧
      tot rs Double.Row.length ≤ 4*RadiusGeom.withTails q.r.B q.X ∧
      (q.U:ℝ) * Zmarks u (heavy q s) ≤ 2 * tot rs Double.bill := by
  apply q.a.heavy_boards q.t2 sel (heavy q s)
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

def cells (k : Keys u E) : Cells (Ends v p L) (Active p L) E where
  light := light q s
  done := q.doneRows
  key := k.key
  row := k.row
  weight := sizeAt u
  price := k.price
  U := q.U

/-- The grid builder only has to establish facts about its own cells.
The physical rows and the light/exceptional partition are fixed. -/
structure GridOK (k : Keys u E) : Prop where
  row : ∀ x ∈ light q s, ∀ l ∈ q.doneRows x, k.row (k.key x l) = l
  scale : ∀ x ∈ light q s, ∀ l ∈ q.doneRows x, k.price (k.key x l) = sizeAt u x
  budget : (∑ e ∈ (cells q s k).candidates, k.price e) ≤
    2^107 * (G q.T:ℝ) * RealTree.budget p L q.r.B

theorem light_enough (k : Keys u E) (h : GridOK q s k) :
    (cells q s k).family.Enough 4 :=
  (cells q s k).enough h.row (fun _ hx => q.many (Finset.mem_filter.mp hx).2)

def LightGeometry (k : Keys u E) (C : Type) : Prop :=
  (cells q s k).family.Geometric C (G q.T:ℝ) (1/(q.U:ℝ)) (RealTree.budget p L q.r.B)

theorem stage (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (k : Keys u E) (h : GridOK q s k) (tr : LightGeometry q s k C) :
    ∃ a : Diag n L E C, DiagOK a (1/(q.U:ℝ)) (RealTree.budget p L q.r.B)
      (G q.T:ℝ) ∧ q.r.diagonal s q.i = a.heavy + a.light := by
  obtain ⟨rs,cert,perturb,twice⟩ := boards q s sel
  have hu : (1:ℝ) ≤ q.U := by exact_mod_cast q.u1
  have hg : (1:ℝ) ≤ G q.T := by exact_mod_cast ClockPath.rank_pos q.t2
  let a := cells q s k
  obtain ⟨f,hf⟩ := a.family.pieces (C := C) hu hg (W_pos q.r) (show (0:ℝ) ≤ 1 by norm_num)
    (Finset.nodup_toList _) (Finset.nodup_toList _) (fun _ => rfl) (fun _ => tr)
  exact ⟨a.diagonal rs (RadiusGeom.withTails q.r.B q.X) (Zmarks u (heavy q s)) f,
    a.diagOK rs _ _ _ _ f q.u1 cert perturb (SameCharge.tails q.r q.valid) twice
      (fun x _ => (size_bounds u x).1.le) h.row h.scale
      (fun _ hx => q.many (Finset.mem_filter.mp hx).2) h.budget hf,partition q s⟩

#print axioms partition
#print axioms boards
#print axioms light_enough
#print axioms stage
end RoundSample
end
