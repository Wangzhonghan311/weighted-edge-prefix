module

public import Proof.Motion
public import Proof.RowMetric

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 1500000
variable {m n : ℕ} {v : Fin n → Edge m} {p : Price m n} {L : ℝ}

abbrev Slice (v : Fin n → Edge m) (p : Price m n) (L : ℝ) := {t // Good v p L t}
abbrev Ends (v : Fin n → Edge m) (p : Price m n) (L : ℝ) := Slice v p L × Bool

def expAt (u : UnitGroup v p L) (t : Slice v p L) : ℕ :=
  Classical.choose (observation_scale u t.property)
def scaleAt (u : UnitGroup v p L) (t : Slice v p L) := L / 2 ^ expAt u t
def timeAt (e : Ends v p L) := e.1.val.val + 1
def rowAt (e : Ends v p L) := if e.2 then (v e.1.val).i else (v e.1.val).j
def ballAt (u : UnitGroup v p L) (e : Ends v p L) :=
  RowMetric.point p u.2.1 (rowAt e) e.1.val
def sizeAt (u : UnitGroup v p L) (e : Ends v p L) := scaleAt u e.1

theorem scale_spec (u : UnitGroup v p L) (t : Slice v p L) :
    scaleAt u t / 2 < d v p t.val ∧ d v p t.val ≤ scaleAt u t :=
  Classical.choose_spec (observation_scale u t.property)
theorem size_bounds (u : UnitGroup v p L) (e : Ends v p L) : 0 < sizeAt u e ∧ sizeAt u e ≤ L := by
  have hp := u.1
  unfold sizeAt scaleAt
  exact ⟨by positivity,div_le_self hp.le (one_le_pow₀ (by norm_num))⟩

theorem endpoint_active (u : UnitGroup v p L) (e : Ends v p L) : rowAt e ∈ active p L := by
  have h := incident u e.1.property
  unfold rowAt
  split
  · exact h.1
  · exact h.2

theorem gain (u : UnitGroup v p L) (t : Slice v p L) :
    let x := ballAt u (t,true)
    let y := ballAt u (t,false)
    let r := t.val.val
    let b := scaleAt u t
    2 * b < 5 * MetricGeom.N (r+1) x y ∧ MetricGeom.N (r+1) x y ≤ 64*b ∧
    b ≤ 26624 * (MetricGeom.D (r+1) x y - MetricGeom.D r x y) := by
  have h := scale_spec u t
  exact RowMetric.endpoints v p t.val u.2.1
    (RowMetric.retained_of_good v p t.val u t.property h.1 h.2)

theorem clean_sum (v : Fin n → Edge m) (p : Price m n) (L : ℝ) :
    (∑ t, clean v p L t) = ∑ t : Slice v p L, d v p t.val := by
  unfold clean
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _)
end EdgePrefix.RealTree
