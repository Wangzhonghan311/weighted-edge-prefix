import Group
noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ}
def GroupGoal : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 1 ≤ n → ∀ (v : Fin n → Edge m) (p : Price m n) (L : ℝ),
    UnitGroup v p L → S v p ≤ 2^310 * M p

theorem group_reduce (g : GroupGoal) : PriceGoal := by
  intro m n hm hn v p
  obtain ⟨a,ha,N,cov⟩ := cover (fun t => max (A1 v p t) (A2 v p t))
  let w := fun k => recode v p (height_pos ha (k+1))
  let z := fun k => normPrice a k p
  let f := fun k t => profit (d (w k) (z k) t) (D (w k) (z k) t)
  have each (t : Fin n) : kept v p t ≤ ∑ k ∈ Finset.range N, f k t := by
    have nn : 0 ≤ ∑ k ∈ Finset.range N, f k t :=
      Finset.sum_nonneg fun k _ => nonneg_profit (w k) (z k) t
    unfold kept
    split
    · exact nn
    · next hb =>
      by_cases hp : 0 < max (A1 v p t) (A2 v p t)
      · obtain ⟨k,hk,hu⟩ := cov t hp
        have he : f k t = profit (d v p t) (D v p t) :=
          recover_profit v p ha k t ⟨hb,hu⟩
        rw [← he]
        exact Finset.single_le_sum (f:=fun j => f j t)
          (fun j _ => nonneg_profit (w j) (z j) t) hk
      · have hi := le_of_not_gt hp
        have eq : d v p t ≤ A1 v p t + A2 v p t := jump_le v p t
        have lo := (max_le_iff.mp hi)
        unfold profit
        split <;> linarith [lo.1,lo.2]
  have ag : (∑ t, kept v p t) ≤ ∑ k ∈ Finset.range N, S (w k) (z k) := by
    have e := Finset.sum_le_sum (s:=Finset.univ) fun t _ => each t
    rw [Finset.sum_comm] at e
    exact e
  have hg := Finset.sum_le_sum (s:=Finset.range N) fun k _ =>
    g m n hm hn (w k) (z k) _ (unit_group v p ha k)
  rw [← Finset.mul_sum] at hg
  have hc : ∑ k ∈ Finset.range N, M (z k) ≤ 80 * M p := normalized ha N p
  unfold bound
  have hg' := ag.trans (hg.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
  have c : (2:ℝ)^310 * 80 + 15/2 ≤ 2^320 := by
    rw [show (320:ℕ) = 310+10 from rfl,pow_add]
    have h : (1:ℝ) ≤ 2^310 := one_le_pow₀ (by norm_num)
    norm_num
    generalize (2:ℝ)^310 = y at h ⊢
    linarith only [h]
  apply (discard v p).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right c (mass_nonneg p))
  rw [add_mul,mul_assoc]
  exact add_le_add_left hg' _

theorem group_target (g : GroupGoal) : Target := target (group_reduce g)
#print axioms group_reduce
#print axioms group_target
end EdgePrefix.RealTree
