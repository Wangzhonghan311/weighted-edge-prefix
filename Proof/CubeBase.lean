module

public import Proof.StaticGeom
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section
namespace Cube
open StaticGeom Matrix
set_option maxHeartbeats 2500000

structure Window where
  f : ℝ → ℝ
  norm : f 0 = 1
  even : ∀ t, f (-t) = f t
  nonneg : ∀ t, 0 ≤ f t
  upper : ∀ t, f t ≤ 1
  supp : ∀ t, 1280 ≤ |t| → f t = 0
  loss : ∀ t, 1 - f t ^ 2 ≤ 14 * t^2 / 1280^2
  bend : ∀ t h, f t ^ 2 - f (t+h)*f (t-h) ≤ 90*h^2/1280^2
  psd : ∀ {X : Type} [Fintype X] (z : X → ℝ),
    (Matrix.of fun i j => f (z i - z j)).PosSemidef

abbrev D := Fin 119
abbrev X (k : ℕ) := Fin k → D
abbrev P (k : ℕ) := X k × X k
def val (a : D) : ℝ := (a.val:ℝ) - 59
def tent (a : D) : ℝ := 60 - |val a|
def wt (a : D) := (tent a)^2
variable {k : ℕ}
def box (x : X k) := ∏ i, wt (x i)
def pt (x : X k) : Point (Fin k) := fun i => 5/2 * val (x i)
def dif (p : P k) := pt p.1 - pt p.2
def pair (F : Point (Fin k) → ℝ) (p : P k) := box p.1 * box p.2 * F (dif p)
def mass (F : Point (Fin k) → ℝ) : ℝ := ∑ p, pair F p

theorem val_rev (a : D) : val a.rev = - val a := by
  have ha : a.rev.val + a.val = 118 := by simp only [Fin.val_rev]; omega
  have he : (a.rev.val:ℝ) + a.val = 118 := by exact_mod_cast ha
  unfold val; linarith

theorem val_bound (a : D) : |val a| ≤ 59 := by
  have h : (a.val:ℝ) ≤ 118 := by exact_mod_cast (show a.val ≤ 118 by omega)
  rw [abs_le]; unfold val; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a.val]
theorem tent_pos (a : D) : 0 < tent a := by unfold tent; linarith [val_bound a]
theorem box_pos (x : X k) : 0 < box x :=
  Finset.prod_pos fun _ _ => pow_pos (tent_pos _) _

def flip (i : Fin k) (p : P k) : P k :=
  (fun j => if j=i then (p.2 j).rev else p.1 j,
   fun j => if j=i then (p.1 j).rev else p.2 j)

def reflection (i : Fin k) : P k ≃ P k :=
  Function.Involutive.toPerm (f:=flip i) (by
    intro p
    ext j <;> by_cases h : j = i <;> simp [flip,h])

theorem flip_dif (i : Fin k) (p : P k) : dif (flip i p) = dif p := by
  funext j
  by_cases h : j = i <;> simp [dif,pt,flip,h,val_rev] <;> ring

theorem flip_pair (F : Point (Fin k) → ℝ) (i : Fin k) (p : P k) :
    pair F (flip i p) = pair F p := by
  unfold pair box
  rw [flip_dif,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  congr 1
  apply Fintype.prod_congr
  intro j
  by_cases h : j = i <;> simp [flip,h,wt,tent,val_rev,mul_comm]

def term (a : Point (Fin k)) (i : Fin k) (p : P k) := a i * (pt p.1 i + pt p.2 i)
theorem flip_off (a : Point (Fin k)) (i j : Fin k) (h : i ≠ j) (p : P k) :
    term a i (flip i p) * term a j (flip i p) = -(term a i p * term a j p) := by
  simp only [term,pt,flip,ite_true,ite_eq_right h.symm,val_rev]
  ring
theorem off (a : Point (Fin k)) (i j : Fin k) (h : i ≠ j) (F : Point (Fin k) → ℝ) :
    ∑ p, pair F p * (term a i p * term a j p) = 0 := by
  let g := fun p => pair F p * (term a i p * term a j p)
  have e : ∑ p, g p = ∑ p, -g p := by
    rw [← Equiv.sum_comp (reflection i) g]
    apply Fintype.sum_congr
    intro p
    change pair F (flip i p) * (term a i (flip i p) * term a j (flip i p)) = _
    rw [flip_pair,flip_off a i j h,mul_neg]
  rw [Finset.sum_neg_distrib] at e
  change ∑ p, g p = 0
  linarith
end Cube
