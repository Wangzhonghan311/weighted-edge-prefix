import MarksJoin
import RunInput
noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1800000

/-- Open geometric task. Use the actual active rows, time axis, scale
extrema and radius history. Supply the shared table and liabilities. -/
def RoundClaim : Prop :=
  ∀ {m n : ℕ} {v : Fin n → Edge m} {p : Price m n} {L : ℝ}
    (u : UnitGroup v p L) (s : Finset (Ends v p L)) (f : Ends v p L → Ends v p L),
    Marks.Selection timeAt (sizeAt u) (ballAt u) s f →
    ∀ B b idx, RunInput.Scales u B b idx →
    ∀ j tests, RunInput.Execution (RunInput.bounded u) B b j tests →
    ∃ q : Payment n (RunInput.Active p L) (budget p L B) (Zmarks u s),
      ∀ i ∈ q.ids, ∃ k ≤ j, ∃ visits,
        q.tables i = RunInput.table (RunInput.bounded u) B b tests k visits

theorem assembled_clean (term : TerminalClaim) (rounds : RoundClaim) : CleanGoal := by
  intro m n hm hn v p L u
  rcases RunInput.observed u with zero | ⟨B,b,idx,j,tests,sc,_,run⟩
  · rw [zero]
    exact mul_nonneg (by positivity) (mass_nonneg p)
  · obtain ⟨s,f,h,_,hs⟩ := Marks.Join.group u term
    obtain ⟨q,real⟩ := rounds u s f h B b idx sc j tests run
    apply paid sc.top sc.cap hs q
    intro i hi'
    obtain ⟨k,_,visits,eq⟩ := real i hi'
    rw [eq,RunInput.table_budget]

theorem conditional_price (t : TerminalClaim) (r : RoundClaim) : PriceGoal :=
  group_reduce (screened (assembled_clean t r))
theorem conditional_target (t : TerminalClaim) (r : RoundClaim) : Target :=
  target (conditional_price t r)
theorem conditional_gap (t : TerminalClaim) (r : RoundClaim) : GapTarget :=
  gap (conditional_target t r)
#print axioms conditional_price
#print axioms conditional_target
#print axioms conditional_gap
end EdgePrefix.RealTree
