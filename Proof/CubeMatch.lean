module

public import Proof.CubeMoves

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom
open scoped Classical
set_option maxHeartbeats 2500000
variable {R : Type} [Fintype R] {k : ℕ} (w : Window) (A : R → Fin k → ℝ)
def amp (p : P k) :=
  Real.sqrt (box p.1) * Real.sqrt (box p.2) * tilt w A Finset.univ (dif p)

theorem amp_nn (p : P k) : 0 ≤ amp w A p :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (tilt_nn _ _ _ _)
theorem amp_sq (p : P k) : (amp w A p)^2 = pair (K w A Finset.univ) p := by
  rw [amp,mul_pow,mul_pow,Real.sq_sqrt (box_pos _).le,Real.sq_sqrt (box_pos _).le]
  rfl
theorem mass_amp : (∑ p, (amp w A p)^2) = mass (K w A Finset.univ) :=
  Fintype.sum_congr _ _ (amp_sq w A)
theorem amp_symm (x y : X k) : amp w A (x,y) = amp w A (y,x) := by
  have e : dif (y,x) = -dif (x,y) := by simp [dif]
  have h : amp w A (x,y)^2 = amp w A (y,x)^2 := by
    rw [amp_sq,amp_sq,pair,pair,e,K_neg]
    dsimp; ring
  exact (sq_eq_sq₀ (amp_nn _ _ _) (amp_nn _ _ _)).mp h

theorem amp_supp (p : P k) (pos : 0 < amp w A p) : Within A 1280 (dif p) := by
  intro r
  by_contra! hg
  have z := w.supp _ hg.le
  have eq : tilt w A Finset.univ (dif p) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r) z
  unfold amp at pos
  rw [eq,mul_zero] at pos
  exact (lt_irrefl _) pos

def credit (i : Fin k) (p : P k) :=
  if live (p.1 i) then amp w A (move i inc p) * amp w A (move i dec p) else 0

theorem credited (i : Fin k) (p : P k) :
    credit w A i p = (box p.1 - edgeFee i p.1) * box p.2 * sides w A Finset.univ i (dif p) := by
  unfold credit
  split
  · next livep =>
    obtain ⟨hi,hd⟩ := move_dif i p livep
    rw [amp,amp,hi,hd,sides,← box_overlap i _ livep]
    change (Real.sqrt (box (act i inc p.1)) * Real.sqrt (box p.2) * _) *
      (Real.sqrt (box (act i dec p.1)) * Real.sqrt (box p.2) * _) = _
    have e := Real.sq_sqrt (box_pos p.2).le
    conv_rhs => arg 1; arg 2; rw [← e]
    ring
  · next h =>
    rw [box_at i,dead _ h,edgeFee,sub_self,zero_mul,zero_mul]

theorem pointCost (i : Fin k) (p : P k) :
    pair (K w A Finset.univ) p - credit w A i p ≤
    edgeFee i p.1 * box p.2 * K w A Finset.univ (dif p) +
    box p.1 * box p.2 *
      ∑ r, toll A i r * K w A (Finset.univ.erase r) (dif p) := by
  rw [credited,pair]
  let T := ∑ r, toll A i r * K w A (Finset.univ.erase r) (dif p)
  have le := windowCost w A Finset.univ i (dif p)
  have cf : edgeFee i p.1 ≤ box p.1 := by
    by_cases h : live (p.1 i)
    · have h' := mul_nonneg (Real.sqrt_nonneg (box (act i inc p.1)))
        (Real.sqrt_nonneg (box (act i dec p.1)))
      rw [box_overlap _ _ h] at h'
      exact sub_nonneg.mp h'
    · rw [box_at i,dead _ h,edgeFee]
  have en : 0 ≤ edgeFee i p.1 := mul_nonneg (fee_nonneg _) (others_nn _ _)
  have tn : 0 ≤ T := Finset.sum_nonneg fun r _ =>
    mul_nonneg (by unfold toll; positivity) (K_nn _ _ _ _)
  have l := mul_le_mul_of_nonneg_left le (mul_nonneg (sub_nonneg.mpr cf) (box_pos p.2).le)
  have pp := mul_nonneg (mul_nonneg en (box_pos p.2).le) tn
  unfold T at pp
  linarith only [l,pp]
end Cube
