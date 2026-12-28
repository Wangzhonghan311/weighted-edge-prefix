import Screen
noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ} {v : Fin n → Edge m} {p : Price m n} {L : ℝ}
def active (p : Price m n) (L : ℝ) :=
  Finset.univ.filter fun i => ∃ t : Fin n, row p i t.val = L
def motion (p : Price m n) (L : ℝ) :=
  ∑ i ∈ active p L, ∑ t ∈ Finset.range (n-1), debit p i t
def budget (p : Price m n) (L B : ℝ) :=
  motion p L + (active p L).card * B

theorem incident (u : UnitGroup v p L) {t : Fin n} (h : Good v p L t) :
    (v t).i ∈ active p L ∧ (v t).j ∈ active p L := by
  have hh := (good_edges u h).2.2
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hh.1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hh.2⟩⟩

theorem budget_bound (p : Price m n) (L B : ℝ) (hb : 0 < B) (hl : B ≤ L) :
    0 ≤ budget p L B ∧ budget p L B ≤ 2 * M p := by
  have le : ∑ i ∈ active p L, rowCost p i ≤ M p := by
    rw [← total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => Finset.sum_nonneg fun t _ => debit_pos _ _ _
  have he : (active p L).card * B ≤ M p := by
    apply le_trans _ le
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hi).2
    exact hl.trans (ht ▸ row_le p i t.val t.isLt.le)
  have hm : motion p L ≤ M p := by
    apply le_trans _ le
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n 1))
        fun j _ _ => debit_pos p i j
  unfold budget
  exact ⟨add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => debit_pos p i t)
    (by positivity),by linarith⟩

theorem observation_scale (u : UnitGroup v p L) {t : Fin n} (h : Good v p L t) :
    ∃ k : ℕ, (L / 2^k)/2 < d v p t ∧ d v p t ≤ L / 2^k := by
  have nn : 0 ≤ D v p t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 < d v p t := by linarith [h.1]
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near ((one_le_div hp).mpr (level_cap u t))
      (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ hp] at lo
  rw [div_lt_iff₀ hp,pow_succ] at hi
  refine ⟨k,?_,?_⟩
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2),div_lt_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith

#print axioms observation_scale
#print axioms budget_bound
end EdgePrefix.RealTree
