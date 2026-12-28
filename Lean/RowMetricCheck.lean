import RowMetric
import Motion

namespace RowMetric.Check
open EdgePrefix
variable {m n : ℕ} {L b : ℝ} (v : Fin n → Edge m) (p : RealTree.Price m n)
  (t : Fin n) (u : RealTree.UnitGroup v p L) (g : RealTree.Good v p L t)
include u g

theorem screened (lo : b/2 < RealTree.d v p t) (hi : RealTree.d v p t ≤ b) :
    MetricGeom.Retained L (v t).a (v t).c b (slice p t (v t).i) (slice p t (v t).j) :=
  retained_of_good v p t u g lo hi

theorem at_observation :
    ∃ k : ℕ, MetricGeom.Retained L (v t).a (v t).c (L/2^k)
      (slice p t (v t).i) (slice p t (v t).j) := by
  obtain ⟨k,lo,hi⟩ := RealTree.observation_scale u g
  exact ⟨k, screened v p t u g lo hi⟩

theorem window_fields :
    let U := point p u.2.1 (v t).i t
    let V := point p u.2.1 (v t).j t
    ∃ k : ℕ, 2 * (L/2^k) < 5 * MetricGeom.N (t.val+1) U V ∧
      MetricGeom.N (t.val+1) U V ≤ 64 * (L/2^k) ∧
      L/2^k ≤ 26624 * (MetricGeom.D (t.val+1) U V - MetricGeom.D t.val U V) := by
  obtain ⟨k,h⟩ := at_observation v p t u g
  exact ⟨k, endpoints v p t u.2.1 h⟩

omit g in
theorem motion :
    (∑ i ∈ RealTree.active p L, ∑ k, stepLength p u.2.1 i k) = RealTree.motion p L := by
  unfold RealTree.motion
  exact Finset.sum_congr rfl fun i _ => sum_steps p u.2.1 i

#print axioms screened
#print axioms at_observation
#print axioms window_fields
#print axioms motion
end RowMetric.Check
