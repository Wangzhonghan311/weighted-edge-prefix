module

public import Proof.CubeBase
public import Proof.PairLawShift

@[expose] public section

noncomputable section
namespace Cube

/-- Finite symmetric pair amplitudes with a partial aligned overlap on every
coordinate yield a causal branching plan. No alignment is needed where h vanishes. -/
theorem law {k : ℕ} {R : Type} (A : R → Fin k → ℝ) (a : P k → ℝ)
    (ha : ∀ p, 0 ≤ a p) (symm : ∀ x y, a (x,y) = a (y,x))
    (pos : 0 < ∑ p, (a p)^2)
    (bound : ∀ p, 0 < a p → StaticGeom.Within A 1280 (dif p))
    (moves : ∀ i : Fin k, ∃ (s t : P k ≃ P k) (h : P k → ℝ),
      (∀ p, 0 ≤ h p) ∧ (∀ p, h p ≤ a (s p)*a (t p)) ∧
      (∀ p, 0 < h p → StaticGeom.shift i 5 (dif (t p)) = dif (s p)) ∧
      (49/50:ℝ) * (∑ p, (a p)^2) ≤ ∑ p, h p) :
    ∃ y, StaticGeom.Plan (StaticGeom.Within A 1280) y := by
  apply StaticGeom.leaf_vectors A (PairLaw.atoms a pos)
    (PairLaw.atoms_mass a pos) (PairLaw.atoms_center a pos symm) _
    (PairLaw.atoms_support a pos A ha bound)
  intro i
  obtain ⟨s,t,h,hn,hp,aligned,high⟩ := moves i
  exact PairLaw.atoms_tv a pos i s t h hn hp aligned high

end Cube
