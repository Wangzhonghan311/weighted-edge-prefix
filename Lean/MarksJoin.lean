import Marked
import Marks

noncomputable section
namespace Marks.Join
open EdgePrefix EdgePrefix.RealTree
open scoped Classical

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
variable (u : UnitGroup v p L) {s : Finset (Ends v p L)} {f : Ends v p L → Ends v p L}

theorem actual_error (f : Ends v p L → Ends v p L) (i : Slice v p L) :
    err u f i = MetricGeom.gap (RowMetric.q v p i.val)
      (MetricGeom.charge (v i.val).a (v i.val).c
        (MetricGeom.project (show i.val.val+1 ≤ n from i.val.isLt) (ballAt u (f (i,true))).val)
        (MetricGeom.project (show i.val.val+1 ≤ n from i.val.isLt) (ballAt u (f (i,false))).val)) := by
  unfold err
  rw [Marks.error_at _ _ _ _ _ _ _ (show timeAt (i,true) ≤ n from i.val.isLt)]
  simp only [timeAt,ballAt,rowAt,RowMetric.point_at,RowMetric.q,ite_true,Bool.false_eq_true,ite_false]
  rfl

theorem at_most_two (s : Finset (Ends v p L)) (i : Slice v p L) :
    (s.filter (fun e => timeAt e = i.val.val+1)).card ≤ 2 := by
  apply Marks.depth_pair (fun t : Slice v p L => t.val.val+1) _ s i
  intro x y eq
  exact Subtype.ext (Fin.ext (Nat.succ.inj eq))

theorem depths :
    Marks.Depths Finset.univ timeAt (sizeAt u)
      (fun i => (i,true)) (fun i => (i,false))
      (fun i => (v i.val).a) (fun i => (v i.val).c) (fun i => d v p i.val) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun i _ => (scale_spec u i).1,
    fun i _ => (scale_spec u i).2,fun i _ => (v i.val).ha,fun i _ => (v i.val).hc⟩

theorem distinct_sides (h : Selection timeAt (sizeAt u) (ballAt u) s f) (i : Slice v p L) :
    f (i,true) ≠ f (i,false) := h.distinct rfl rfl (gain u i).1

theorem label_budget (h : Selection timeAt (sizeAt u) (ballAt u) s f) :
    (∑ a ∈ s, Marks.weight Finset.univ (fun i : Slice v p L => d v p i.val)
      (fun i => (i,true)) (fun i => (i,false)) f a) ≤ Zmarks u s := by
  exact Finset.sum_le_sum fun a _ =>
    h.weight_le (depths u).scale (depths u).hi a (size_bounds u a).1.le

theorem group (claim : TerminalClaim) :
    ∃ s : Finset (Ends v p L), ∃ f : Ends v p L → Ends v p L,
      Selection timeAt (sizeAt u) (ballAt u) s f ∧
      (∀ i : Slice v p L, f (i,true) ≠ f (i,false)) ∧
      (∑ i : Slice v p L, d v p i.val) ≤ 2^63 * Zmarks u s := by
  obtain ⟨s,f,h⟩ := greedy timeAt (sizeAt u) (ballAt u) (fun e => (size_bounds u e).1.le)
  exact ⟨s,f,h,distinct_sides u h,absorbed claim u h⟩

#print axioms actual_error
#print axioms at_most_two
#print axioms depths
#print axioms distinct_sides
#print axioms label_budget
#print axioms group
end Marks.Join
end
