module

public import Proof.Normalize
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ}
theorem cover (u : Fin n → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ t, 0 < u t → ∃ k ∈ Finset.range N,
       2 * height a (k+1) ≤ u t ∧ u t < 4 * height a (k+1) := by
  let F := Finset.univ.filter (fun t => 0 < u t)
  by_cases h : F.Nonempty
  · obtain ⟨l,hl,lo⟩ := Finset.exists_min_image F u h
    obtain ⟨r,_,hi⟩ := Finset.exists_max_image F u h
    have hp := (Finset.mem_filter.mp hl).2
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (u r/u l) (show (1:ℝ)<2 by norm_num)
    refine ⟨u l/4,by linarith,N,?_⟩
    intro t ht
    have ht' : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    obtain ⟨k,hk,hu⟩ := exists_nat_pow_near ((one_le_div hp).mpr (lo t ht'))
      (show (1:ℝ)<2 by norm_num)
    have lt : (2:ℝ)^k < 2^N :=
      lt_of_le_of_lt (hk.trans (div_le_div_of_nonneg_right (hi t ht') hp.le)) hN
    refine ⟨k,Finset.mem_range.mpr ?_,?_⟩
    · exact lt_of_not_ge fun he => lt.not_ge (pow_le_pow_right₀ (by norm_num) he)
    rw [le_div_iff₀ hp] at hk
    rw [div_lt_iff₀ hp,pow_succ] at hu
    unfold height
    rw [pow_succ]
    constructor <;> linarith
  · exact ⟨1,by norm_num,0,fun t ht => False.elim (h ⟨t,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ht⟩⟩)⟩

def Band (v : Fin n → Edge m) (p : Price m n) (h : ℝ) (t : Fin n) : Prop :=
  ¬unbalanced v p t ∧ 2*h ≤ max (A1 v p t) (A2 v p t) ∧ max (A1 v p t) (A2 v p t) < 4*h

theorem band_bound {v : Fin n → Edge m} {p : Price m n} {t : Fin n} {h : ℝ}
    (hh : 0 < h) (hb : Band v p h t) :
    (1/16 ≤ A1 v p t/(8*h) ∧ A1 v p t/(8*h) ≤ 1/2 ∧ h ≤ row p (v t).i t.val) ∧
    (1/16 ≤ A2 v p t/(8*h) ∧ A2 v p t/(8*h) ≤ 1/2 ∧ h ≤ row p (v t).j t.val) := by
  have aux : ∀ x : ℝ, min (A1 v p t) (A2 v p t) ≤ x → x ≤ max (A1 v p t) (A2 v p t) →
      ∀ y : ℝ, x ≤ 1/2*y → 1/16 ≤ x/(8*h) ∧ x/(8*h) ≤ 1/2 ∧ h ≤ y := by
    intro x hx hx' y hy
    obtain ⟨h1,h2,h3⟩ := hb
    unfold unbalanced at h1
    have pos : 0 < 8*h := by positivity
    rw [le_div_iff₀ pos,div_le_iff₀ pos]
    constructor
    · linarith
    constructor <;> linarith
  exact ⟨aux _ (min_le_left _ _) (le_max_left _ _) _
    (mul_le_mul_of_nonneg_right (v t).ha.2 (row_pos _ _ _)),
    aux _ (min_le_right _ _) (le_max_right _ _) _
    (mul_le_mul_of_nonneg_right (v t).hc.2 (row_pos _ _ _))⟩

def recode (v : Fin n → Edge m) (p : Price m n) {h : ℝ} (hh : 0 < h) (t : Fin n) : Edge m :=
  if b : Band v p h t then
    let bd := band_bound hh b
    ⟨(v t).i,(v t).j,(v t).distinct,A1 v p t/(8*h),A2 v p t/(8*h),
       ⟨le_trans (by norm_num) bd.1.1,bd.1.2.1⟩,⟨le_trans (by norm_num) bd.2.1,bd.2.2.1⟩⟩
  else ⟨(v t).i,(v t).j,(v t).distinct,0,0,by norm_num,by norm_num⟩

theorem saturated {a x : ℝ} (ha : 0 < a) (k : ℕ) (hx : height a (k+1) ≤ x) :
    ramp a k x = height a (k+1) := by
  have hl : height a k ≤ x := by linarith [twice a k,height_pos ha k]
  unfold ramp
  rw [min_eq_right hx,min_eq_right hl,twice]; ring
end EdgePrefix.RealTree
