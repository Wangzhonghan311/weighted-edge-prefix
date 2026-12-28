import PairLawOverlap
noncomputable section
namespace Cube.PairLaw
open Function StaticGeom
open scoped Classical
set_option maxHeartbeats 1500000
variable {α β : Type} [Fintype α]

/-- The common support includes both translated images, even where h is zero. -/
theorem distance (X Y : α → β) (u v h : α → ℝ) {Z : ℝ}
    (hZ : 0 ≤ Z) (su : ∑ p, (u p)^2 = Z) (sv : ∑ p, (v p)^2 = Z)
    (hn : ∀ p, 0 ≤ h p) (hp : ∀ p, h p ≤ u p * v p)
    (align : ∀ p, 0 < h p → X p = Y p)
    (high : (49/50:ℝ) * Z ≤ ∑ p, h p) :
    (∑ᶠ z, |fiber X (fun p => (u p)^2) z - fiber Y (fun p => (v p)^2) z|) ≤
      (2/5:ℝ) * Z := by
  let S := Finset.univ.image X ∪ Finset.univ.image Y
  let F := fiber X (fun p => (u p)^2)
  let G := fiber Y (fun p => (v p)^2)
  have ix (p : α) : X p ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ p))
  have iy (p : α) : Y p ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem Y (Finset.mem_univ p))
  have sub : support (fun z => |F z - G z|) ⊆ (S : Set β) := by
    intro z hz
    by_contra ho
    have f0 : F z = 0 := by
      by_contra hh
      obtain ⟨p,rfl,_⟩ := witness hh
      exact ho (ix p)
    have g0 : G z = 0 := by
      by_contra hh
      obtain ⟨p,rfl,_⟩ := witness hh
      exact ho (iy p)
    exact (mem_support.mp hz) (by rw [f0, g0, sub_self, abs_zero])
  change (∑ᶠ z, |F z - G z|) ≤ _
  rw [finsum_eq_sum_of_support_subset _ sub]
  apply l1_of_overlap S F G hZ
    (fiber_nonneg X _ (fun p => sq_nonneg (u p)))
    (fiber_nonneg Y _ (fun p => sq_nonneg (v p)))
    ((total X _ ix).trans su) ((total Y _ iy).trans sv)
  apply high.trans
  rw [← total X h ix]
  exact Finset.sum_le_sum fun z _ => overlap X Y u v h hn hp align z

variable {k : ℕ}

/-- The +5/2 argument of the density places an atom at its -5/2 translate.
The -5/2 argument places the second atom at its +5/2 translate. -/
theorem midpoint (i : Fin k) (x y : Point (Fin k)) (e : shift i 5 y = x) :
    (StaticGeom.trans i (5/2)).symm x = (StaticGeom.trans i (-(5/2))).symm y := by
  subst x
  change shift i (-(5/2)) (shift i 5 y) = shift i (-(-(5/2))) y
  funext j
  by_cases h : j = i <;> simp [shift,h]
  ring

theorem unscaled (a : P k → ℝ) (i : Fin k) (s t : P k ≃ P k) (h : P k → ℝ)
    (hn : ∀ p, 0 ≤ h p) (hp : ∀ p, h p ≤ a (s p)*a (t p))
    (aligned : ∀ p, 0 < h p → shift i 5 (dif (t p)) = dif (s p))
    (high : (49/50:ℝ) * (∑ p, (a p)^2) ≤ ∑ p, h p) :
    (∑ᶠ z, |fiber dif (fun p => (a p)^2) (shift i (5/2) z) -
      fiber dif (fun p => (a p)^2) (shift i (-(5/2)) z)|) ≤
        (2/5:ℝ) * (∑ p, (a p)^2) := by
  let X := fun p => (StaticGeom.trans i (5/2)).symm (dif (s p))
  let Y := fun p => (StaticGeom.trans i (-(5/2))).symm (dif (t p))
  have left (z : Point (Fin k)) :
      fiber dif (fun p => (a p)^2) (shift i (5/2) z) =
        fiber X (fun p => (a (s p))^2) z :=
    reindex dif (fun p => (a p)^2) s (StaticGeom.trans i (5/2)) z
  have right (z : Point (Fin k)) :
      fiber dif (fun p => (a p)^2) (shift i (-(5/2)) z) =
        fiber Y (fun p => (a (t p))^2) z :=
    reindex dif (fun p => (a p)^2) t (StaticGeom.trans i (-(5/2))) z
  simp_rw [left, right]
  exact distance X Y (fun p => a (s p)) (fun p => a (t p)) h
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (s.sum_comp (fun p => (a p)^2)) (t.sum_comp (fun p => (a p)^2))
    hn hp (fun p he => midpoint i _ _ (aligned p he)) high

theorem atoms_tv (a : P k → ℝ) (pos : 0 < ∑ p, (a p)^2)
    (i : Fin k) (s t : P k ≃ P k) (h : P k → ℝ)
    (hn : ∀ p, 0 ≤ h p) (hp : ∀ p, h p ≤ a (s p)*a (t p))
    (aligned : ∀ p, 0 < h p → shift i 5 (dif (t p)) = dif (s p))
    (high : (49/50:ℝ) * (∑ p, (a p)^2) ≤ ∑ p, h p) :
    variation (atoms a pos) i ≤ 1/5 := by
  rw [variation, vol, Fintype.sum_unique]
  change (∑ᶠ z, |(∑ p, (a p)^2)⁻¹ * fiber dif (fun p => (a p)^2) (shift i (5/2) z) -
    (∑ p, (a p)^2)⁻¹ * fiber dif (fun p => (a p)^2) (shift i (-(5/2)) z)|) / 2 ≤ _
  simp only [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr pos), ← mul_finsum]
  rw [inv_mul_eq_div]
  have hv := (div_le_iff₀ pos).mpr (unscaled a i s t h hn hp aligned high)
  linarith only [hv]

#print axioms distance
#print axioms midpoint
#print axioms atoms_tv
end Cube.PairLaw
