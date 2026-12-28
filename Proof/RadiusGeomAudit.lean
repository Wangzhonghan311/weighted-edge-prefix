module

public import Proof.RadiusGeom

@[expose] public section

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

end RadiusGeom.Audit
