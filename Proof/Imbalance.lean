module

public import Proof.Loss

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
set_option maxHeartbeats 1500000
variable {m n : ℕ}
def A1 (v : Fin n → Edge m) (p : Price m n) (t : Fin n) := (v t).a * row p (v t).i t.val
def A2 (v : Fin n → Edge m) (p : Price m n) (t : Fin n) := (v t).c * row p (v t).j t.val
def unbalanced (v : Fin n → Edge m) (p : Price m n) (t : Fin n) : Prop :=
  4 * min (A1 v p t) (A2 v p t) < max (A1 v p t) (A2 v p t)
open scoped Classical
def kept (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :=
  if unbalanced v p t then 0 else profit (d v p t) (D v p t)

theorem row_split (p : Price m n) (i : Fin m) (t : Fin n) :
    row p i t.val = shrink p i t + layer t (fun h => |both p h i|) := by
  rw [layerExpression]
  unfold shrink layer
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp [dropAt]

theorem diff_le (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :
    |A1 v p t - A2 v p t| ≤ D v p t + weighted v p t := by
  let e := v t
  have h : |e.a * layer t (fun h => |both p h e.i|) -
      e.c * layer t (fun h => |both p h e.j|)| ≤ D v p t := by
    unfold layer
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro f _
    let h : Hist n := ⟨t,f⟩
    have key : meanSum v p h = e.a * both p h e.i - e.c * both p h e.j := by
      simp only [meanSum,q,both,h,e]
      ring
    change abs (e.a * |both p h e.i| - e.c * |both p h e.j|) ≤ |meanSum v p h|
    rw [key]
    simpa only [abs_mul,abs_of_nonneg e.ha.1,abs_of_nonneg e.hc.1] using
      abs_abs_sub_abs_le_abs_sub (e.a * both p h e.i) (e.c * both p h e.j)
  have ha := mul_nonneg e.ha.1 (shrink_pos p e.i t)
  have hc := mul_nonneg e.hc.1 (shrink_pos p e.j t)
  change |e.a*row p e.i t.val-e.c*row p e.j t.val| ≤ D v p t + (e.a*shrink p e.i t+e.c*shrink p e.j t)
  rw [row_split,row_split]
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem local_discard (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :
    profit (d v p t) (D v p t) ≤ kept v p t + 15 * weighted v p t := by
  have hn : 0 ≤ weighted v p t :=
    add_nonneg (mul_nonneg (v t).ha.1 (shrink_pos _ _ _))
      (mul_nonneg (v t).hc.1 (shrink_pos _ _ _))
  unfold kept
  split
  · next hu =>
    rw [unbalanced] at hu
    unfold profit
    split
    · next pos =>
      have dj : d v p t ≤ A1 v p t + A2 v p t := jump_le v p t
      have ho := abs_le.mp (diff_le v p t)
      rcases le_total (A1 v p t) (A2 v p t) with h|h
      · rw [min_eq_left h,max_eq_right h] at hu
        linarith
      · rw [min_eq_right h,max_eq_left h] at hu
        linarith
    · linarith
  · linarith

theorem discard (v : Fin n → Edge m) (p : Price m n) :
    S v p ≤ (∑ t, kept v p t) + 15/2 * M p := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun t _ => local_discard v p t
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  unfold S
  linarith only [hh,total_weighted v p]

end EdgePrefix.RealTree
