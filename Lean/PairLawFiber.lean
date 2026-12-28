import CubeBase
noncomputable section
namespace Cube.PairLaw
open scoped Classical
open Function StaticGeom
set_option maxHeartbeats 1200000
variable {α β : Type} [Fintype α]

/-- Signed push-forward from a finite set to an arbitrary space. -/
def fiber (X : α → β) (w : α → ℝ) (z : β) : ℝ :=
  ∑ p with X p = z, w p

theorem witness {X : α → β} {w : α → ℝ} {z : β} (h : fiber X w z ≠ 0) :
    ∃ p, X p = z ∧ w p ≠ 0 := by
  obtain ⟨p,hp,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p,(Finset.mem_filter.mp hp).2,hw⟩

theorem fiber_fin (X : α → β) (w : α → ℝ) : HasFiniteSupport (fiber X w) := by
  apply (Set.finite_range X).subset
  intro z hz
  obtain ⟨p,hp,_⟩ := witness (mem_support.mp hz)
  exact ⟨p,hp⟩

theorem fiber_nonneg (X : α → β) (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) (z : β) :
    0 ≤ fiber X w z := Finset.sum_nonneg fun p _ => hw p

theorem total {S : Finset β} (X : α → β) (w : α → ℝ) (h : ∀ p, X p ∈ S) :
    ∑ z ∈ S, fiber X w z = ∑ p, w p :=
  Finset.sum_fiberwise_of_maps_to (fun i _ => h i) w

theorem weighted (X : α → β) (w : α → ℝ) (f : β → ℝ) :
    ∑ᶠ z, fiber X w z * f z = ∑ p, w p * f (X p) := by
  let S := Finset.univ.image X
  have im (p : α) : X p ∈ S := Finset.mem_image_of_mem X (Finset.mem_univ p)
  have sub : support (fun z => fiber X w z * f z) ⊆ (S : Set β) := by
    intro z hz
    have hn : fiber X w z ≠ 0 := left_ne_zero_of_mul (mem_support.mp hz)
    obtain ⟨p,rfl,_⟩ := witness hn
    exact im p
  rw [finsum_eq_sum_of_support_subset _ sub,
    ← total X (fun p => w p * f (X p)) im]
  apply Finset.sum_congr rfl
  intro z _
  rw [fiber, Finset.sum_mul, fiber]
  exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]

theorem fiber_sum (X : α → β) (w : α → ℝ) :
    ∑ᶠ z, fiber X w z = ∑ p, w p := by
  simpa only [mul_one] using weighted X w (fun _ => 1)

/-- Evaluating at a translated point moves each atom by the inverse translation. -/
theorem reindex (X : α → β) (w : α → ℝ) (s : α ≃ α) (T : β ≃ β) (z : β) :
    fiber X w (T z) = fiber (fun p => T.symm (X (s p))) (fun p => w (s p)) z := by
  simp only [fiber, Finset.sum_filter, Equiv.symm_apply_eq]
  exact (s.sum_comp (fun p => if X p = T z then w p else 0)).symm

variable {k : ℕ} (a : P k → ℝ) (pos : 0 < ∑ p, (a p)^2)

/-- Squared amplitudes normalized after summation on each difference fiber. -/
def atoms (pos : 0 < ∑ p, (a p)^2) : Density (Fin k) Unit where
  w := fun _ z => (∑ p, (a p)^2)⁻¹ * fiber dif (fun p => (a p)^2) z
  fin := fun _ => HasFiniteSupport.mul_right _ (fiber_fin _ _)
  nn := fun _ z => mul_nonneg (inv_pos.mpr pos).le
      (fiber_nonneg _ _ (fun _ => sq_nonneg _) z)

theorem atoms_mass : vol (atoms a pos).w = 1 := by
  rw [vol, Fintype.sum_unique]
  change (∑ᶠ z, (∑ p, (a p)^2)⁻¹ * fiber dif (fun p => (a p)^2) z) = 1
  rw [← mul_finsum, fiber_sum, inv_mul_cancel₀ pos.ne']

theorem atoms_center (symm : ∀ x y, a (x,y) = a (y,x)) (i : Fin k) :
    avg (atoms a pos) (fun _ z => z i) = 0 := by
  let f := fun p : P k => (a p)^2 * dif p i
  have e : (∑ p, f p) = ∑ p, -f p := by
    rw [← Equiv.sum_comp (Equiv.prodComm (X k) (X k)) f]
    apply Fintype.sum_congr
    rintro ⟨x,y⟩
    change (a (y,x))^2 * (pt y i - pt x i) = -((a (x,y))^2 * (pt x i - pt y i))
    rw [symm y x]
    ring
  rw [Finset.sum_neg_distrib] at e
  have h : ∑ p, f p = 0 := by linarith only [e]
  rw [avg, vol, Fintype.sum_unique]
  change (∑ᶠ z, (∑ p, (a p)^2)⁻¹ * fiber dif (fun p => (a p)^2) z * z i) = 0
  simp only [mul_assoc, ← mul_finsum]
  rw [weighted dif _ (fun z => z i)]
  exact mul_eq_zero_of_right _ h

theorem atoms_support {R : Type} (A : R → Fin k → ℝ) (ha : ∀ p, 0 ≤ a p)
    (bound : ∀ p, 0 < a p → Within A 1280 (dif p)) (m : Unit)
    (z : Point (Fin k)) (hz : 0 < (atoms a pos).w m z) : Within A 1280 z := by
  have hn : fiber dif (fun p => (a p)^2) z ≠ 0 := right_ne_zero_of_mul hz.ne'
  obtain ⟨p,rfl,hp⟩ := witness hn
  apply bound p
  exact lt_of_le_of_ne (ha p) (fun e => hp (by rw [← e]; norm_num))

#print axioms reindex
#print axioms atoms_mass
#print axioms atoms_center
#print axioms atoms_support
end Cube.PairLaw
