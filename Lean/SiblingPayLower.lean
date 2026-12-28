import SiblingPayPath
noncomputable section
namespace EdgePrefix.RealTree.SiblingPay
open scoped Classical
set_option maxHeartbeats 1500000

variable {m n k j : ℕ} {v : Fin n → Edge m} {p : Price m n} {L b : ℝ}
  {E : Type} {r : Fin j → Fin k} {C w : E → Fin k → ℝ} {N : E → ℝ}
  {U : (Fin k → Bool) → StaticGeom.Point (Fin k)}

def depth (g : Fin k → Slice v p L) (i : Fin k) : ℕ := (g i).val.val
def actual (g : Fin k → Slice v p L) (i : Fin k) : MetricGeom.Price (depth g i + 1) :=
  RowMetric.q v p (g i).val

def value (g : Fin k → Slice v p L) (V : (Fin k → Bool) → StaticGeom.Point (Fin k))
    (i : Fin k) :=
  pairing (actual g i) (test (depth g) (actual g) V i)

theorem depth_mono {g : Fin k → Slice v p L} (hg : StrictMono (fun i => (g i).val)) :
    StrictMono (depth g) :=
  fun _ _ e => hg e

theorem good_value {g : Fin k → Slice v p L} (hg : StrictMono (fun i => (g i).val))
    (P : StaticGeom.Payoff r C w N U) (a : Fin j) :
    d v p (g (r a)).val / 15 ≤ value g U (r a) := by
  apply le_trans _ (good_pair (depth g) (actual g) (depth_mono hg) P a)
  change _ ≤ MetricGeom.jump (RowMetric.q v p (g (r a)).val) -
    7/4 * MetricGeom.mass (MetricGeom.down (RowMetric.q v p (g (r a)).val))
  rw [RowMetric.jump_eq_d, RowMetric.down_eq_D]
  linarith only [(g (r a)).property.1]

theorem any_value (g : Fin k → Slice v p L) (P : StaticGeom.Payoff r C w N U)
    (i : Fin k) (hi : d v p (g i).val ≤ b) :
    d v p (g i).val / 15 ≤ value g U i + 4096 * b := by
  have h := pairing_abs (actual g i) (test (depth g) (actual g) U i)
    (fun z => P.bounded _ _)
  have l := (neg_le_abs _).trans h
  change -value g U i ≤ 2560 * MetricGeom.mass (RowMetric.q v p (g i).val) at l
  have hq := (MetricGeom.jump_bounds (RowMetric.q v p (g i).val)).2
  rw [RowMetric.jump_eq_d, RowMetric.down_eq_D] at hq
  have nn : 0 ≤ d v p (g i).val := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith only [l, hq, hi, (g i).property.1, nn]

/-- Charge the loss only off the image of the selected good columns. -/
theorem aggregate {P : ℕ} (hr : StrictMono r) (hc : k ≤ j + 2^40 * P)
    (hb : 0 ≤ b) (x y : Fin k → ℝ) (good : ∀ a, x (r a) / 15 ≤ y (r a))
    (all : ∀ i, x i / 15 ≤ y i + 4096 * b) :
    (∑ i, x i) / 15 ≤ (∑ i, y i) + 4096 * (2^40 * (P : ℝ) * b) := by
  let bad := Finset.univ \ (Finset.univ.image r)
  have card : bad.card ≤ 2^40 * P := by
    unfold bad
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have h (i : Fin k) : x i / 15 ≤ y i + if i ∈ bad then 4096 * b else 0 := by
    by_cases e : i ∈ bad
    · rw [ite_eq_left e]
      exact all i
    · rw [ite_eq_right e, add_zero]
      have im : i ∈ Finset.univ.image r := by
        by_contra h
        exact e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp im
      exact good a
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_ite_mem _ bad (fun _ => 4096*b), Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at s
  have hcard : (bad.card : ℝ) ≤ 2^40 * (P : ℝ) := by exact_mod_cast card
  have cost := mul_le_mul_of_nonneg_right hcard hb
  linarith only [s,cost]

theorem lower [Fintype E] {g : Fin k → Slice v p L}
    (hg : StrictMono (fun i => (g i).val)) (hb : 0 ≤ b) (hd : ∀ i, d v p (g i).val ≤ b)
    (hr : StrictMono r) (hc : k ≤ j + 2^40 * Fintype.card E)
    (P : StaticGeom.Payoff r C w N U) :
    (∑ i, d v p (g i).val) / 15 ≤ (∑ i, value g U i) +
      4096 * (2^40 * (Fintype.card E : ℝ) * b) :=
  aggregate hr hc hb (fun i => d v p (g i).val) (value g U)
    (good_value hg P) (fun i => any_value g P i (hd i))

#print axioms good_value
#print axioms any_value
#print axioms lower
end EdgePrefix.RealTree.SiblingPay
