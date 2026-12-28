module

public import Proof.SameChargeStop

@[expose] public section

noncomputable section
namespace SameCharge
open scoped Classical
open Finset GridGeom
set_option maxHeartbeats 1200000

/-- Subdivide a cumulative debit at a finite set of cuts. -/
theorem cut_bound (F : ℝ → ℝ) (K : ℝ) (cuts : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ cuts, z ≤ x ∨ y ≤ z) → F y - F x ≤ K*(y-x)) :
    F b - F a ≤ K*(b-a) := by
  induction cuts using Finset.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with h|h
    · simp [h]
    exact step _ _ le_rfl h le_rfl (by simp)
  | @insert c cuts _ ih =>
    by_cases inside : a < c ∧ c < b
    · have l := ih inside.1.le (fun x y hx hxy hy h =>
        step x y hx hxy (hy.trans inside.2.le) (by
          intro z hz
          rcases mem_insert.mp hz with rfl | hm
          · exact Or.inr hy
          · exact h z hm))
      have r := ih inside.2.le (fun x y hx hxy hy h =>
        step x y (inside.1.le.trans hx) hxy hy (by
          intro z hz
          rcases mem_insert.mp hz with rfl | hm
          · exact Or.inl hx
          · exact h z hm))
      linarith
    · apply ih hab
      intro x y hx hxy hy h
      apply step x y hx hxy hy
      intro z hz
      rcases mem_insert.mp hz with rfl | hm
      · exact or_iff_not_imp_left.mpr fun h' =>
          hy.trans (le_of_not_gt (fun lt => inside ⟨hx.trans_lt (lt_of_not_ge h'),lt⟩))
      · exact h z hm

variable {I : Type}
/-- Exact finite integration. Intervals are left-open and right-closed. -/
theorem pack (s : Finset I) (lo hi : I → ℝ) (L : ℝ) (N : ℕ)
    (pos : 0 ≤ L) (fit : ∀ i ∈ s, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ L)
    (count : ∀ x : ℝ, (s.filter fun i => lo i < x ∧ x ≤ hi i).card ≤ N) :
    ∑ i ∈ s, (hi i - lo i) ≤ (N : ℝ)*L := by
  let F (x : ℝ) := ∑ i ∈ s, (min x (hi i) - min x (lo i))
  have z : F 0 = 0 := by
    apply sum_eq_zero
    intro i hi'
    obtain ⟨a,b,_⟩ := fit i hi'
    rw [min_eq_left (a.trans b),min_eq_left a,sub_self]
  have e : F L = ∑ i ∈ s, (hi i - lo i) := by
    apply sum_congr rfl
    intro i hi'
    obtain ⟨_,a,b⟩ := fit i hi'
    rw [min_eq_right b,min_eq_right (a.trans b)]
  have bd := cut_bound F N (s.image lo ∪ s.image hi) pos
  rw [z,e,sub_zero,sub_zero] at bd
  apply bd
  intro x y _ xy _ cuts
  have eq : F y - F x = ∑ i ∈ s, if lo i < y ∧ y ≤ hi i then y-x else 0 := by
    unfold F
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi'
    have c := cuts (lo i) (mem_union_left _ (mem_image_of_mem _ hi'))
    have d := cuts (hi i) (mem_union_right _ (mem_image_of_mem _ hi'))
    have h := (fit i hi').2.1
    rcases c with c|c
    · rcases d with d|d
      · rw [min_eq_right (d.trans xy.le),min_eq_right (c.trans xy.le),
          min_eq_right d,min_eq_right c,sub_self,ite_eq_right (fun h => xy.not_ge (h.2.trans d))]
      · rw [min_eq_left d,min_eq_right (c.trans xy.le),min_eq_left (xy.le.trans d),
          min_eq_right c,ite_eq_left (And.intro (c.trans_lt xy) d)]
        ring
    · rw [min_eq_left (c.trans h),min_eq_left c,min_eq_left (xy.le.trans (c.trans h)),
        min_eq_left (xy.le.trans c),ite_eq_right (fun h => c.not_gt h.1)]
      ring
  rw [eq,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count y) (sub_nonneg.mpr xy.le)

/-- Full-time length in the same coordinate used by GridGeom. -/
theorem span_eq {n : ℕ} (X : Fin n → I → ℝ) {t u : Fin (n+1)} (tu : t ≤ u) (i : I) :
    RadiusGeom.span X t u i =
      Linear.atTime (fun k => X k i) u - Linear.atTime (fun k => X k i) t := by
  unfold RadiusGeom.span Linear.atTime
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc] at tu ⊢
  split_ifs <;> first | omega | ring

end SameCharge
