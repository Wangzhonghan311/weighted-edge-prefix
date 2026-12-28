import ClockPathTime

/-! The physical predicates use only an endpoint, an active row and
a common real time. No separate list of visits or order is supplied. -/
noncomputable section
namespace ClockPath
open ShiftGeom ShiftGeom.Steps EdgePrefix EdgePrefix.RealTree RunInput MetricGeom
open scoped Classical
variable {m n : ℕ} {L B : ℝ} {p : RealTree.Price m n} {v : Fin n → Edge m}
  {X : Fin n → Active p L → ℝ}

def opposite (e : Ends v p L) : Ends v p L := (e.1,!e.2)

@[simp] theorem opposite_opposite (e : Ends v p L) : opposite (opposite e) = e := by
  simp [opposite]

def start (e : Ends v p L) := birth e.1.val.val

theorem full_mark (u : UnitGroup v p L) (e : Ends v p L) :
    mass (MetricGeom.project (show timeAt e ≤ n from e.1.val.isLt) (ballAt u e).val) = L := by
  change mass (MetricGeom.project (show e.1.val.val+1 ≤ n from e.1.val.isLt)
    (RowMetric.point p u.2.1 (rowAt e) e.1.val).val) = L
  rw [RowMetric.point_at, RowMetric.slice_mass]
  have h := (good_edges u e.1.property).2.2
  unfold rowAt
  split
  · exact h.1
  · exact h.2

namespace Allocation
variable (a : Allocation p L B X) (u : UnitGroup v p L) (e : Ends v p L) (r : Active p L)

def delay (x : ℝ) := (a.schedule r).value x - (a.schedule r).value (start e)
def error (x : ℝ) := N (timeAt e) (ballAt u e) ((a.path r).z x)

theorem error_continuous : Continuous (a.error u e r) := by
  unfold error N MetricGeom.gap mass
  apply continuous_finsetSum
  intro i _
  simp only [Pi.sub_apply]
  apply Continuous.abs
  apply Continuous.sub continuous_const
  unfold observe MetricGeom.project push
  exact continuous_finsetSum _ fun j _ => a.continuous r j

theorem error_lip {x y : ℝ} (l : start e ≤ x) (xy : x ≤ y) (h : y ≤ pre n) :
    |a.error u e r y - a.error u e r x| ≤ (a.schedule r).value y - (a.schedule r).value x := by
  let z := fun t => observe (timeAt e) ((a.path r).z t)
  let c := observe (timeAt e) (ballAt u e)
  have bound : MetricGeom.gap (z x) (z y) ≤ _ := a.motion r (i := e.1.val.val) l xy h
  have p := gap_tri c (z x) (z y)
  have q := gap_tri c (z y) (z x)
  rw [gap_symm (z y) (z x)] at q
  change |MetricGeom.gap c (z y) - MetricGeom.gap c (z x)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [p,q,bound]

theorem error_tail : B ≤ a.error u e r (pre n) := by
  let t : timeAt e ≤ n := e.1.val.isLt
  let z := (a.path r).z (pre n)
  have h := (mass_push z.val (ancestor t)).trans (a.tail r).1
  have d := mass_change (MetricGeom.project t (ballAt u e).val) (MetricGeom.project t z.val)
  rw [full_mark, abs_le] at d
  unfold error
  rw [N_at t]
  exact le_trans (show B ≤ L - mass (MetricGeom.project t z.val) by
    change mass (MetricGeom.project t z.val) ≤ L-B at h
    linarith only [h]) d.2

theorem distance_at_layer (t : Fin n) :
    MetricGeom.D (timeAt e) (ballAt u e) ((a.path r).z (birth t.val)) =
      distance (RunInput.bounded u) e.1.val.succ t.succ (endpoint u e) r := by
  rw [a.at_layer]
  unfold distance RadiusGeom.projected
  rw [RunInput.ball_eq]
  rfl

theorem delay_at_layer {t : Fin n} (h : e.1.val ≤ t) :
    a.delay e r (birth t.val) = RadiusGeom.span X e.1.val.succ t.succ r :=
  a.span r h

/-- A physical visit on the real interpolation, including its tail. -/
def Visit (H : ℝ) (x : ℝ) : Prop :=
  start e ≤ x ∧ x ≤ pre n ∧ a.delay e r x ≤ H * sizeAt u e ∧
    a.error u e r x ≤ sizeAt u e / 2^84

def Twice (H : ℝ) : Prop :=
  (∃ x, a.Visit u e r H x) ∧ (∃ y, a.Visit u (opposite e) r H y)

theorem twice_symm (H : ℝ) : a.Twice u (opposite e) r H ↔ a.Twice u e r H := by
  unfold Twice
  rw [opposite_opposite, and_comm]

theorem not_twice {H x y : ℝ} (h : ¬ a.Twice u e r H)
    (other : a.Visit u (opposite e) r H y) (l : start e ≤ x) (b : x ≤ pre n)
    (d : a.delay e r x ≤ H * sizeAt u e) :
    sizeAt u e / 2^84 < a.error u e r x :=
  lt_of_not_ge fun near => h ⟨⟨x,l,b,d,near⟩,⟨y,other⟩⟩

theorem visit_at_layer {t : Fin (n+1)} {H : ℝ} (h : e.1.val.succ ≤ t)
    (d : RadiusGeom.span X e.1.val.succ t r ≤ H * sizeAt u e)
    (near : 5 * distance (RunInput.bounded u) e.1.val.succ t (endpoint u e) r ≤ sizeAt u e / 2^84) :
    ∃ s : Fin n, s.succ = t ∧ a.Visit u e r H (birth s.val) := by
  induction t using Fin.cases with
  | zero => simp at h
  | succ s =>
    have st := Fin.succ_le_succ_iff.mp h
    refine ⟨s,rfl,birth_mono st,birth_end s,?_,?_⟩
    · rw [a.delay_at_layer e r st]; exact d
    · apply (D_lower u.1 _ _ _).trans
      rw [a.distance_at_layer]
      exact near

#print axioms error_continuous
#print axioms error_lip
#print axioms error_tail
#print axioms visit_at_layer
end Allocation
end ClockPath
end

