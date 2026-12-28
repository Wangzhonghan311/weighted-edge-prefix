import HitSliceTransfer
import SameChargeBall

/-! Discharge both physical-row counts from the actual passing tests and
the strict old-radius invariant. Applies equally to same and mixed rounds. -/
noncomputable section
namespace HitSlice
open EdgePrefix EdgePrefix.RealTree RunInput ClockPath ShiftGeom.Steps MetricGeom
open CutGeom CutGeom.Scene Cross
open scoped Classical
set_option maxHeartbeats 1200000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L B : ℝ}
  {X : Fin n → Active p L → ℝ} {u : UnitGroup v p L} {a : Allocation p L B X} {E : Type}

theorem count_eq {Y : Type} (l : List Y) : (Height.countR l : ℝ) = l.length := by
  unfold Height.countR
  induction l with
  | nil => simp
  | cons x l ih => rw [Cross.cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

variable (q : SameCharge.Stage u) (b : Batch u q.a E) (eqH : b.H = q.h)
local notation "M" => Ends v p L
local notation "R" => Active p L

theorem stage_high (A : M) (hm : ¬ q.r.Medium A) (hi : q.r.first A = q.i) :
    q.High A := by
  refine ⟨hi,?_⟩
  change GridGeom.K (q.r.tests q.i).T * sizeAt u A <
    (q.r.tests q.i).R (VisitSplit.birth A) (endpoint u A)
  rw [← hi]
  linarith only [lt_of_not_ge hm,(size_bounds u A).1]

include eqH in
theorem stage_num (A : M) (hm : ¬ q.r.Medium A) (hi : q.r.first A = q.i) :
    quota q.T ≤ Height.countR (b.witnesses A) := by
  have sub : SameCharge.group q.r A ⊆ (b.witnesses A).toFinset := by
    intro l hl
    apply List.mem_toFinset.mpr
    apply b.of_visit (t := q.visit A l)
    rw [eqH]
    exact q.physical (stage_high q A hm hi) hl
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [SameCharge.group_card q.r A q.i hi] at h
  rw [count_eq]
  exact Nat.cast_le.mpr h

theorem roomK : 3*(10*q.h) ≤ GridGeom.K q.T := by
  change 3*(10*q.d^2) ≤ q.d^4
  have sq : 30 ≤ q.d^2 := by nlinarith only [q.dlarge]
  have bd := mul_le_mul_of_nonneg_right sq (sq_nonneg q.d)
  linarith only [bd]

include eqH in
theorem stage_contained (A : M) (hm : ¬ q.r.Medium A) (hi : q.r.first A = q.i) :
    (b.nearby A).toFinset ⊆ q.ball A (endpoint u A) := by
  intro l hl
  have near : q.a.error u A l (start A) ≤ 10*b.H * sizeAt u A :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hl)).2
  rw [eqH] at near
  have cmp := MetricGeom.D_upper u.1 (timeAt A) (ballAt u A) ((q.a.path l).z (start A))
  change MetricGeom.D (timeAt A) (ballAt u A) ((q.a.path l).z (start A)) ≤
    3*q.a.error u A l (start A) at cmp
  rw [show start A = ShiftGeom.Steps.birth A.1.val.val from rfl,
    q.a.distance_at_layer u A l A.1.val] at cmp
  have bound := mul_le_mul_of_nonneg_right (roomK q) (size_bounds u A).1.le
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt ?_ (stage_high q A hm hi).2⟩
  exact cmp.trans (by change 3*q.a.error u A l (start A) ≤ _; linarith only [near,bound])

include eqH in
theorem stage_pop (A : M) (hm : ¬ q.r.Medium A) (hi : q.r.first A = q.i) :
    Height.countR (b.nearby A) ≤ (q.T:ℝ) := by
  have nd : (b.nearby A).Nodup := (Finset.nodup_toList _).sublist List.filter_sublist
  have h := (Finset.card_le_card (stage_contained q b eqH A hm hi)).trans
    (q.population A (endpoint u A)).le
  rw [List.toFinset_card_of_nodup nd] at h
  rw [count_eq]
  exact Nat.cast_le.mpr h

include eqH in
theorem stage_slices (nm : b.marks.Nodup) (nl : b.labels.Nodup)
    (early : ∀ A ∈ b.marks, ¬ q.r.Medium A ∧ q.r.first A = q.i)
    (sep : b.Separated) (valid : ∀ A ∈ b.marks, b.uses A ∈ b.labels)
    (scale : ∀ A ∈ b.marks, b.be (b.uses A) = sizeAt u A)
    (used : ∀ e ∈ b.labels, ∃ A ∈ b.marks, b.uses A = e)
    (fit : b.Fit) (anchor : b.Anchor) (freq : b.Frequency) :
    ∃ c : Rounds.Pieces ℕ ℝ, Rounds.Slices c (tot b.marks (sizeAt u)) (tot b.labels b.be)
      (GridGeom.G q.T:ℝ) (1/(q.U:ℝ)) (RealTree.budget p L q.r.B) 1 := by
  apply b.slices (T := q.T) _ (SameCharge.tails q.r q.valid)
  exact ⟨q.t2,eqH,nm,nl,fun A _ => q.r.scales.upper A.1,sep,valid,scale,used,
    fit,anchor,freq,
    fun A ma => stage_num q b eqH A (early A ma).1 (early A ma).2,
    fun A ma => stage_pop q b eqH A (early A ma).1 (early A ma).2⟩

#print axioms stage_num
#print axioms stage_pop
#print axioms stage_slices
end HitSlice
