import Payment
import Marks
noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 2000000
variable {m n : ℕ} {v : Fin n → Edge m} {p : Price m n} {L : ℝ}

def Zmarks (u : UnitGroup v p L) (s : Finset (Ends v p L)) := ∑ e ∈ s, sizeAt u e
def err (u : UnitGroup v p L) (f : Ends v p L → Ends v p L) (t : Slice v p L) :=
  Marks.error timeAt (ballAt u) f (t,true) (t,false) (v t.val).a (v t.val).c

/-- Terminal-label inequality restricted to the chosen assignment. Still open. -/
def TerminalClaim : Prop :=
  ∀ {m n : ℕ} {v : Fin n → Edge m} {p : Price m n} {L : ℝ}
    (u : UnitGroup v p L) (s : Finset (Ends v p L)) (f : Ends v p L → Ends v p L),
    Marks.Selection timeAt (sizeAt u) (ballAt u) s f →
    (∑ t : Slice v p L, d v p t.val) ≤ 2^62 * ((∑ e ∈ s, Marks.weight Finset.univ
      (fun t : Slice v p L => d v p t.val) (fun t => (t,true)) (fun t => (t,false)) f e)
       + ∑ t, err u f t)

theorem error_bound (u : UnitGroup v p L) {s : Finset (Ends v p L)} {f : Ends v p L → Ends v p L}
    (h : Marks.Selection timeAt (sizeAt u) (ballAt u) s f) :
    (∑ t, err u f t) ≤ (2*Marks.theta) * ∑ t : Slice v p L, d v p t.val := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  apply (h.error_le (t,true) (t,false) rfl rfl (v t.val).ha (v t.val).hc).trans
  change Marks.theta * scaleAt u t ≤ _
  have b := (scale_spec u t).1
  have c := mul_le_mul_of_nonneg_left (show scaleAt u t ≤ 2*d v p t.val by linarith)
    Marks.theta_pos.le
  linarith

theorem absorbed (claim : TerminalClaim) (u : UnitGroup v p L) {s : Finset (Ends v p L)}
    {f : Ends v p L → Ends v p L} (h : Marks.Selection timeAt (sizeAt u) (ballAt u) s f) :
    (∑ t : Slice v p L, d v p t.val) ≤ 2^63 * Zmarks u s := by
  have dp : Marks.Depths Finset.univ timeAt (sizeAt u)
      (fun t : Slice v p L => (t,true)) (fun t => (t,false))
      (fun t => (v t.val).a) (fun t => (v t.val).c) (fun t => d v p t.val) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun t _ => (scale_spec u t).1,
     fun t _ => (scale_spec u t).2,fun t _ => (v t.val).ha,fun t _ => (v t.val).hc⟩
  exact h.bound dp (fun e => (size_bounds u e).1.le) (claim u s f h)

theorem extremes (u : UnitGroup v p L) (t : Slice v p L) :
    ∃ B b, 0 < b ∧ 0 < B ∧ B ≤ L ∧ (∀ r, b ≤ scaleAt u r ∧ scaleAt u r ≤ B) ∧
    (∃ r, scaleAt u r = b) ∧ (∃ r, scaleAt u r = B) := by
  have ne : (Finset.univ : Finset (Slice v p L)).Nonempty := ⟨t,Finset.mem_univ _⟩
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image _ (scaleAt u) ne
  obtain ⟨j,_,hi⟩ := Finset.exists_max_image _ (scaleAt u) ne
  have hj := size_bounds u (j,true)
  exact ⟨scaleAt u j,scaleAt u i,(size_bounds u (i,true)).1,hj.1,hj.2,
    fun r => ⟨lo r (Finset.mem_univ _),hi r (Finset.mem_univ _)⟩,⟨i,rfl⟩,⟨j,rfl⟩⟩

#print axioms error_bound
#print axioms absorbed
#print axioms extremes
end EdgePrefix.RealTree
