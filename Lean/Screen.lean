import Reduce
noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ} {v : Fin n → Edge m} {p : Price m n} {L : ℝ}

def Good (v : Fin n → Edge m) (p : Price m n) (L : ℝ) (t : Fin n) : Prop :=
  15*D v p t < 8*d v p t ∧
  262144 * shrink p (v t).i t ≤ L ∧ 262144 * shrink p (v t).j t ≤ L ∧
  weighted v p t ≤ d v p t / 15

def clean (v : Fin n → Edge m) (p : Price m n) (L : ℝ) (t : Fin n) : ℝ :=
  if Good v p L t then d v p t else 0

theorem level_cap (u : UnitGroup v p L) (t : Fin n) : d v p t ≤ L := by
  have b (i : Fin m) (x : ℝ) (h : x ≤ 1/2) : x * row p i t.val ≤ 1/2 * L :=
    mul_le_mul h (u.2.1 i t.val) (row_pos _ _ _) (by norm_num)
  linarith only [jump_le v p t,b (v t).i _ (v t).ha.2,b (v t).j _ (v t).hc.2]

theorem good_edges (u : UnitGroup v p L) {t : Fin n} (h : Good v p L t) :
    1/16 ≤ (v t).a ∧ 1/16 ≤ (v t).c ∧ row p (v t).i t.val = L ∧ row p (v t).j t.val = L := by
  rcases u.2.2 t with z|ok
  · have hh := jump_le v p t
    rw [z.1,z.2] at hh
    have nn : 0 ≤ D v p t := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [h.1]
  · exact ok

theorem sum_shrink (p : Price m n) : ∑ t, ∑ i, shrink p i t ≤ M p := by
  rw [Finset.sum_comm]
  unfold M
  rw [Fintype.sum_prod_type,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
       (f:=fun (c : Child n) i => |p (c,i) - project p (c,i)|)]
  exact Finset.sum_le_sum fun i _ => shrink_row p i

theorem screen_local (u : UnitGroup v p L) (t : Fin n) :
    profit (d v p t) (D v p t) ≤ clean v p L t +
      262144 * (∑ i, shrink p i t) + 15 * weighted v p t := by
  have nn : 0 ≤ weighted v p t := add_nonneg
    (mul_nonneg (v t).ha.1 (shrink_pos _ _ _)) (mul_nonneg (v t).hc.1 (shrink_pos _ _ _))
  have ss : 0 ≤ ∑ i, shrink p i t := Finset.sum_nonneg fun i _ => shrink_pos p i t
  have l (i : Fin m) : shrink p i t ≤ ∑ j, shrink p j t :=
    Finset.single_le_sum (f:=fun j => shrink p j t) (fun j _ => shrink_pos _ _ _) (Finset.mem_univ i)
  have dn : 0 ≤ d v p t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold profit clean
  split
  · next hg =>
    split
    · linarith
    · next bad =>
      unfold Good at bad
      by_contra! h
      exact bad ⟨hg, by linarith [l (v t).i,level_cap u t],
        by linarith [l (v t).j,level_cap u t],by linarith⟩
  · split <;> linarith

theorem screen (u : UnitGroup v p L) :
    S v p ≤ (∑ t, clean v p L t) + (262144+15) * M p := by
  have b := Finset.sum_le_sum (s:=Finset.univ) fun t _ => screen_local u t
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at b
  unfold S
  linarith only [b,sum_shrink p,total_weighted v p,mass_nonneg p]

def CleanGoal : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 1 ≤ n → ∀ (v : Fin n → Edge m) (p : Price m n) (L : ℝ),
    UnitGroup v p L → (∑ t, clean v p L t) ≤ 2^296 * M p

theorem screened (g : CleanGoal) : GroupGoal := by
  intro m n hm hn v p L u
  have c : (2:ℝ)^296 + (262144+15) ≤ 2^310 := by
    rw [show (310:ℕ) = 296+14 from rfl,pow_add]
    have h : (2:ℝ)^6 ≤ 2^296 := pow_le_pow_right₀ (by norm_num) (by decide)
    norm_num at h ⊢
    generalize (2:ℝ)^296 = y at h ⊢
    linarith only [h]
  apply (screen u).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right c (mass_nonneg p))
  rw [add_mul ((2:ℝ)^296)]
  exact add_le_add_left (g m n hm hn v p L u) _

theorem clean_target (g : CleanGoal) : Target := group_target (screened g)
#print axioms good_edges
#print axioms screen
#print axioms clean_target
end EdgePrefix.RealTree
