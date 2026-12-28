module

public import Proof.RoundSampleBatch
public import Proof.HitSliceParams

@[expose] public section

/-! Interfaces for the two grids. Only potential users and actual
supporting rows appear here; no sampled assignment is an input. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 1500000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {E : Type}

namespace Family
variable (a : Family (Ends v p L) E)

/-- A point between two potential users of e (possibly the same user). -/
def covers (e : E) (t : ℝ) : Prop :=
  ∃ x ∈ a.marks, ∃ y ∈ a.marks, a.link x e ∧ a.link y e ∧
     ClockPath.start x ≤ t ∧ t ≤ ClockPath.start y

end Family

variable (q : SameCharge.Stage u) (a : Family (Ends v p L) E)
  (owner : E → Active p L) (price : E → MetricGeom.Ball n L)

/-- Price approximation at the actual marked endpoint. -/
def Fits (u : UnitGroup v p L) (a : Family (Ends v p L) E)
    (price : E → MetricGeom.Ball n L) : Prop :=
  ∀ x ∈ a.marks, ∀ e, a.link x e →
    MetricGeom.N (timeAt x) (ballAt u x) (price e) ≤ 66*sizeAt u x

/-- The label price is tested at the birth of a mark in this family. -/
def Anchors : Prop :=
  ∀ e ∈ a.labels, ∀ c ∈ a.marks, a.covers e (ClockPath.start c) →
    MetricGeom.N (timeAt c) (q.z (owner e) (ClockPath.start c)) (price e) ≤ q.h*a.price e

/-- A subset version lets the caller use any larger bounding window. -/
def Multiplicity : Prop :=
  ∀ (l : Active p L) (y t : ℝ) (F : Finset E),
    (∀ e ∈ F, e ∈ a.labels ∧ a.price e = y ∧ owner e = l ∧ a.covers e t) →
    (F.card:ℝ) ≤ HitSlice.limit q.h

structure Supports : Prop where
  fit : Fits u a price
  anchor : Anchors q a owner price
  overlap : Multiplicity q a owner

/-- The selections never add users or support spans. -/
theorem selected_span (t : a.Selection) {e : E} {z : ℝ}
    (h : ∃ x ∈ t.marks, ∃ y ∈ t.marks, t.totalUse x = e ∧ t.totalUse y = e ∧
        ClockPath.start x ≤ z ∧ z ≤ ClockPath.start y) :
    a.covers e z := by
  obtain ⟨x,mx,y,my,hx,hy,lo,hi⟩ := h
  refine ⟨x,t.fromMarks.subset mx,y,t.fromMarks.subset my,?_,?_,lo,hi⟩
  · rw [← hx]; exact (t.enters mx).2
  · rw [← hy]; exact (t.enters my).2

/-- The list count used in CutGeom is a genuine set count. -/
theorem tally_set {E : Type} (xs : List E) (nd : xs.Nodup) (P : E → Prop) :
    (CutGeom.tally xs P : ℝ) = ((xs.toFinset.filter P).card:ℝ) := by
  have eq : ∀ l : List E, tot l (fun e => Height.takeIf (P e) (1:ℝ)) =
      (l.map (fun e => Height.takeIf (P e) (1:ℝ))).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [Cross.cons,List.map_cons,List.sum_cons,ih]
  rw [CutGeom.tally,eq,← List.sum_toFinset _ nd]
  simp only [Height.takeIf,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

end RoundSample
end
