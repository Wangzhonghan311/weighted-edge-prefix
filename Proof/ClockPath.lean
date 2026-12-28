module

public import Proof.ShiftGeomMetric
public import Proof.RunInput
public import Proof.Marks

@[expose] public section

/-! A continuous terminal-valued lift of the physical row.  In a moving
interval the visible projection interpolates to the projected next price.
The two sides of a depth change have identical old projections. -/
noncomputable section
namespace ClockPath
open ShiftGeom ShiftGeom.Steps MetricGeom
variable {n : ℕ} {L : ℝ}

def blend (a b : Ball n L) (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) : Ball n L :=
  ⟨fun j => (1-u) * a.val j + u * b.val j, by
    calc
      _ ≤ mass (fun j => (1-u) * a.val j) + mass (fun j => u * b.val j) := by
        unfold mass
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun _ _ => abs_add_le _ _
      _ ≤ (1-u)*L + u*L := by
        rw [mass_scale, mass_scale, abs_of_nonneg (sub_nonneg.mpr hi), abs_of_nonneg lo]
        exact add_le_add (mul_le_mul_of_nonneg_left a.property (sub_nonneg.mpr hi))
          (mul_le_mul_of_nonneg_left b.property lo)
      _ = L := by ring⟩

def interpolate (a b : Ball n L) (i : ℕ) (x : ℝ) :=
  blend a b (portion i x) (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)

variable (z : ℕ → Ball n L)

def draw : ℕ → ℝ → Ball n L
  | 0, _ => z 0
  | k+1, x => interpolate (draw k x) (z (k+1)) k x

theorem right (k : ℕ) {x : ℝ} (h : pre k ≤ x) : draw z k x = z k := by
  cases k with
  | zero => rfl
  | succ i =>
    have e : stop i ≤ x := by unfold stop pre; unfold pre at h; push_cast at h; linarith
    apply Subtype.ext
    funext j
    simp only [draw, interpolate, blend, after e, sub_self, zero_mul, one_mul, zero_add]

theorem cut {i k : ℕ} (ik : i ≤ k) {x : ℝ} (h : x ≤ birth i) :
    draw z k x = draw z i x := by
  induction k, ik using Nat.le_induction with
  | base => rfl
  | succ k ik ih =>
    have e : x ≤ birth k := by
      unfold birth pre at *
      linarith [Nat.cast_le (α := ℝ) |>.mpr ik]
    rw [draw, ih]
    apply Subtype.ext
    funext j
    simp only [interpolate, blend, before e, sub_zero, one_mul, zero_mul, add_zero]

theorem still {i k : ℕ} (ik : i ≤ k) {x : ℝ} (l : pre i ≤ x) (h : x ≤ birth i) :
    draw z k x = z i := (cut z ik h).trans (right z i l)

theorem born {i k : ℕ} (ik : i ≤ k) : draw z k (birth i) = z i :=
  still z ik (by unfold birth; linarith) le_rfl

theorem stopped {i k : ℕ} (ik : i < k) : draw z k (stop i) = z (i+1) := by
  apply still z (show i+1 ≤ k from ik)
  all_goals simp only [birth, stop, pre, Nat.cast_add, Nat.cast_one] <;> linarith

theorem draw_step {i k : ℕ} (ik : i < k) {x : ℝ} (l : birth i ≤ x) (h : x ≤ stop i) :
    draw z k x = interpolate (z i) (z (i+1)) i x := by
  have hn : x ≤ birth (i+1) := by
    unfold stop pre at h
    unfold birth pre
    push_cast
    linarith
  rw [cut z (show i+1 ≤ k from ik) hn, draw, right z i (by unfold birth at l; linarith)]

theorem coordinate (k : ℕ) (j : Hist n) :
    Continuous (fun x => (draw z k x).val j) := by
  induction k with
  | zero => exact continuous_const (y := (z 0).val j)
  | succ i ih =>
    have hp : Continuous (portion i) :=
      continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))
    exact (((continuous_const (y := (1:ℝ))).sub hp).mul ih).add
      (hp.mul (continuous_const (y := (z (i+1)).val j)))

theorem affine {i k : ℕ} (ik : i < k) {x : ℝ} (l : birth i ≤ x) (h : x ≤ stop i)
    (r : ℕ) (j : Hist (min r n)) :
    observe r (draw z k x) j =
    (stop i - x) * observe r (z i) j + (x - birth i) * observe r (z (i+1)) j := by
  rw [draw_step z ik l h]
  simp only [observe, project, push, interpolate, blend, on_step l h,
    show 1 - (x - birth i) = stop i - x by unfold birth stop; ring,
    Finset.sum_add_distrib, Finset.mul_sum]

def linear (S : Steps) (hl : 0 < L)
    (pay : ∀ i, i < S.n → N (i+1) (z i) (z (i+1)) ≤ S.len i) :
    ShiftGeom.Prices.Linear S n L where
  positive := hl
  z := draw z S.n
  first x hx := by
    have a : (0:ℝ) ≤ birth 0 := by norm_num [birth,pre]
    rw [cut z (Nat.zero_le _) (hx.trans a), cut z (Nat.zero_le _) a]
    rfl
  last x hx := by rw [right z _ hx, right z _ le_rfl]
  same i hi x l h := by
    rw [still z hi.le l h, still z hi.le le_rfl (l.trans h)]
  affine i hi x l h j := by
    rw [born z hi.le, stopped z hi]
    exact affine z hi l h _ _
  budget i hi := by rw [born z hi.le, stopped z hi]; exact pay i hi

end ClockPath
end
