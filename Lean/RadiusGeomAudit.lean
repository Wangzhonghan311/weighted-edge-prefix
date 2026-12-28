import RadiusGeom
open RadiusGeom Finset
namespace RadiusGeom.Audit

-- A list containing its own row. The old right hand side is not the solution.
theorem self_share (b : ℝ) (hb : 0 ≤ b) :
    ∃ x : Unit → ℝ, (∀ i, x i = b + flow (fun _ => univ) 2 x i) ∧ x () = 2*b := by
  have col : ∀ j : Unit, ((column (fun _ => univ) j).card : ℝ) / 2 ≤ 1 / 2 := by
    intro j
    simp [column]
  obtain ⟨x,e,_⟩ := solve (by norm_num) (by norm_num) col (fun _ => b) (fun _ => hb)
  refine ⟨x,e,?_⟩
  have h := e ()
  simp [flow] at h
  linarith

-- At column sum one and positive source, even unrestricted real solutions fail.
theorem boundary : ¬ ∃ x : Unit → ℝ, ∀ i, x i = 1 + flow (fun _ => univ) 1 x i := by
  rintro ⟨x,eq⟩
  have h := eq ()
  simp [flow] at h

#print axioms self_share
#print axioms boundary
end RadiusGeom.Audit
#print axioms RadiusGeom.column_lt
#print axioms RadiusGeom.column_sum
#print axioms RadiusGeom.flow_mass
#print axioms RadiusGeom.residual_nonneg
#print axioms RadiusGeom.solve
#print axioms RadiusGeom.Params.one
#print axioms RadiusGeom.Params.posD
#print axioms RadiusGeom.Params.posK
#print axioms RadiusGeom.Params.small
#print axioms RadiusGeom.paperParams
#print axioms RadiusGeom.column_bound
#print axioms RadiusGeom.solveStep
#print axioms RadiusGeom.Step.backwards
#print axioms RadiusGeom.total_nonneg
#print axioms RadiusGeom.budget_nonneg
#print axioms RadiusGeom.telescope
#print axioms RadiusGeom.row_variation
#print axioms RadiusGeom.variation_budget
#print axioms RadiusGeom.aggregate
#print axioms RadiusGeom.factor
#print axioms RadiusGeom.length_bound
#print axioms RadiusGeom.solveRound
#print axioms RadiusGeom.accrue_total
#print axioms RadiusGeom.adjusted_total
#print axioms RadiusGeom.initialControl
#print axioms RadiusGeom.Control.nonneg
#print axioms RadiusGeom.Control.six
#print axioms RadiusGeom.Control.tails
#print axioms RadiusGeom.Control.sixteen
#print axioms RadiusGeom.split_slack
#print axioms RadiusGeom.Control.next
#print axioms RadiusGeom.Control.grid
#print axioms RadiusGeom.finiteRank
#print axioms RadiusGeom.span_self
#print axioms RadiusGeom.span_left
#print axioms RadiusGeom.span_mono
#print axioms RadiusGeom.value_iff
#print axioms RadiusGeom.score_iff
#print axioms RadiusGeom.Invariant.input
#print axioms RadiusGeom.Params.ge_one
#print axioms RadiusGeom.Valid.present
#print axioms RadiusGeom.Valid.shift
#print axioms RadiusGeom.Valid.retreat
#print axioms RadiusGeom.makeCut
#print axioms RadiusGeom.Cut.nested
#print axioms RadiusGeom.Cut.raw
#print axioms RadiusGeom.Cut.population
#print axioms RadiusGeom.Cut.invariant
#print axioms RadiusGeom.weighted_eq
#print axioms RadiusGeom.startState
#print axioms RadiusGeom.State.extend
#print axioms RadiusGeom.State.advance
#print axioms RadiusGeom.State.recover
#print axioms RadiusGeom.Run.state
#print axioms RadiusGeom.Run.advance
#print axioms RadiusGeom.Run.finish
#print axioms RadiusGeom.Run.peel
#print axioms RadiusGeom.Run.each
#print axioms RadiusGeom.construct
#print axioms RadiusGeom.projected_self
#print axioms RadiusGeom.projected_tri
#print axioms RadiusGeom.projected_backward
#print axioms RadiusGeom.projected_path
#print axioms RadiusGeom.priceMotion
#print axioms RadiusGeom.terminal_zero
#print axioms RadiusGeom.projected_at
#print axioms RadiusGeom.delta_eq
#print axioms RadiusGeom.rawMotion
#print axioms RadiusGeom.constructPrices
