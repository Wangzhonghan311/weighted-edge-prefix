import SiblingPayNorm
noncomputable section
namespace EdgePrefix.RealTree.SiblingPay
open scoped Classical
set_option maxHeartbeats 1800000
variable {m n k : ℕ} {v : Fin n → Edge m} {p : Price m n} {L b : ℝ}

/-- A single scale of retained times, in actual chronological order.
The finite label set can be any cover of the used labels. -/
theorem one_scale (H : Analysis) (u : UnitGroup v p L)
    (f : Ends v p L → Ends v p L) (g : Fin k → Slice v p L)
    (hg : StrictMono (fun i => (g i).val))
    (hb : 0 ≤ b) (hd : ∀ i, d v p (g i).val ≤ b)
    (M : Finset (Ends v p L)) (hm : ∀ i c, f (g i,c) ∈ M) :
    (∑ i, d v p (g i).val) / 15 ≤
      4096 * (2^40 * (M.card : ℝ) * b + (∑ i, err u f (g i)) +
        Real.sqrt ((M.card : ℝ) * b * ∑ i, d v p (g i).val)) := by
  let l : Fin k → ↥M := fun i => ⟨f (g i,true),hm i true⟩
  let r : Fin k → ↥M := fun i => ⟨f (g i,false),hm i false⟩
  let Z : ↥M → MetricGeom.Ball n L := fun e => ballAt u e.val
  let a : Fin k → ℝ := fun i => (v (g i).val).a
  let c : Fin k → ℝ := fun i => (v (g i).val).c
  let x : Fin k → ℝ := fun i => d v p (g i).val
  obtain ⟨j,s,hs,hc,U,P⟩ := discrete_tests H l r a c
    (fun i => ⟨(good_edges u (g i).property).1, (v (g i).val).ha.2⟩)
    (fun i => ⟨(good_edges u (g i).property).2.1, (v (g i).val).hc.2⟩)
  have lo := lower hg hb hd hs hc P
  have up := Finset.sum_le_sum (s := Finset.univ) fun i _ => projected_value u f hg P i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at up
  have leaf := terminal_bound P Z (fun z => path (depth g) (actual g) z)
  have norm := size_bound l r a c x u.1.le hd (fun i => actual_coeff u (g i))
  have bound := up.trans (add_le_add_left (leaf.trans
    (mul_le_mul_of_nonneg_left norm (by norm_num))) _)
  rw [Fintype.card_coe] at lo bound
  have err0 : 0 ≤ ∑ i, err u f (g i) :=
    Finset.sum_nonneg fun i _ => err_nonneg u f _
  have sqrt0 := Real.sqrt_nonneg ((M.card : ℝ) * b * ∑ i, d v p (g i).val)
  dsimp only [x] at bound
  linarith only [lo,bound,err0,sqrt0]

theorem one_scale_twice (H : Analysis) (u : UnitGroup v p L)
    (f : Ends v p L → Ends v p L) (g : Fin k → Slice v p L)
    (hg : StrictMono (fun i => (g i).val))
    (hb : 0 ≤ b) (hd : ∀ i, d v p (g i).val ≤ b)
    (M : Finset (Ends v p L)) (hm : ∀ i c, f (g i,c) ∈ M) :
    (∑ i, d v p (g i).val) / 15 ≤
      4096 * (2^40 * (2 * (M.card : ℝ)) * b + (∑ i, err u f (g i)) +
        Real.sqrt ((2 * (M.card : ℝ)) * b * ∑ i, d v p (g i).val)) := by
  have hn : 0 ≤ ∑ i, d v p (g i).val :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : (M.card : ℝ) ≤ 2 * (M.card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M.card]
  apply (one_scale H u f g hg hb hd M hm).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM (by positivity)) hb) _)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM hb) hn))) (by norm_num)

#print axioms one_scale
#print axioms one_scale_twice
end EdgePrefix.RealTree.SiblingPay
