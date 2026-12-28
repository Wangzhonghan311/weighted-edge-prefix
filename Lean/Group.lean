import Buckets
noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ}

def UnitGroup (v : Fin n → Edge m) (p : Price m n) (L : ℝ) : Prop :=
  0 < L ∧ (∀ i t, row p i t ≤ L) ∧ ∀ t : Fin n,
    ((v t).a = 0 ∧ (v t).c = 0) ∨
    (1/16 ≤ (v t).a ∧ 1/16 ≤ (v t).c ∧ row p (v t).i t.val = L ∧ row p (v t).j t.val = L)

theorem unit_group (v : Fin n → Edge m) (p : Price m n) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    UnitGroup (recode v p (height_pos ha (k+1))) (normPrice a k p) (8*height a (k+1)) := by
  have hh := height_pos ha (k+1)
  refine ⟨by positivity,?_,?_⟩
  · intro i t
    rw [mass_norm ha,ramp_eq ha]
    have h := mul_le_mul_of_nonneg_left
      (min_le_left (1:ℝ) (max 0 (2*row p i t/height a (k+1)-1))) hh.le
    linarith
  · intro t
    by_cases hb : Band v p (height a (k+1)) t
    · have h := band_bound hh hb
      right
      simp only [recode,dite_eq_left hb,mass_norm ha,saturated ha k h.1.2.2,saturated ha k h.2.2.2]
      exact ⟨h.1.1,h.2.1,True.intro,True.intro⟩
    · left; simp [recode,hb]

theorem restore {a s : ℝ} (ha : 0 < a) (k : ℕ) (hs : height a (k+1) ≤ s) (c x : ℝ) :
    c*s/(8*height a (k+1)) * (8*factor a k s*x) = c*x := by
  have hp := height_pos ha (k+1)
  have sp := lt_of_lt_of_le hp hs
  unfold factor
  rw [saturated ha k hs]
  field_simp

theorem recover (v : Fin n → Edge m) (p : Price m n) {a : ℝ} (ha : 0 < a) (k : ℕ)
    (h : Hist n) (hb : Band v p (height a (k+1)) h.1) (b : Bool) :
    q (recode v p (height_pos ha (k+1))) (normPrice a k p) h b = q v p h b := by
  have bd := band_bound (height_pos ha (k+1)) hb
  simp only [q,recode,dite_eq_left hb,normPrice,A1,A2,restore ha k bd.1.2.2,restore ha k bd.2.2.2]

theorem recover_profit (v : Fin n → Edge m) (p : Price m n) {a : ℝ} (ha : 0 < a) (k : ℕ)
    (t : Fin n) (hb : Band v p (height a (k+1)) t) :
    let w := recode v p (height_pos ha (k+1))
    let z := normPrice a k p
    profit (d w z t) (D w z t) = profit (d v p t) (D v p t) := by
  dsimp only
  congr 1
  · unfold d layer
    apply Finset.sum_congr rfl
    intro f _
    simp only [jump,recover v p ha k ⟨t,f⟩ hb]
  · unfold D layer
    apply Finset.sum_congr rfl
    intro f _
    simp only [meanSum,recover v p ha k ⟨t,f⟩ hb]

theorem nonneg_profit (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :
    0 ≤ profit (d v p t) (D v p t) := by
  unfold profit
  split
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl
#print axioms unit_group
#print axioms recover_profit
end EdgePrefix.RealTree
