import MarksJoin
import RunInput

/-! The two first rounds of the original, oriented endpoints (proof.tex 941–994).
The marked side is never exchanged with its opposite to enforce an order. -/
noncomputable section
namespace VisitSplit
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom
open scoped Classical
set_option maxHeartbeats 1400000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

def opposite (e : Ends v p L) : Ends v p L := (e.1,!e.2)
def birth (e : Ends v p L) : Fin (n+1) := e.1.val.succ

/-- Exactly the data universally quantified in RoundClaim, before the mark set. -/
structure Plan (u : UnitGroup v p L) where
  B : ℝ
  b : ℝ
  idx : Slice v p L → ℕ
  last : ℕ
  tests : ℕ → RadiusGeom.Test n (Active p L)
  scales : Scales u B b idx
  run : Execution (bounded u) B b last tests

theorem near (u : UnitGroup v p L) (e : Ends v p L) :
    distance (bounded u) (birth e) (birth e) (endpoint u e) (endpoint u (opposite e)) ≤
      192 * sizeAt u e := nearby u e.1 e.2

namespace Plan
variable (r : Plan u) (e : Ends v p L)

def first : ℕ :=
  (r.run.firstCrossing (birth e) (endpoint u e)
    (size_bounds u e).1 (r.scales.upper e.1)).choose

theorem first_spec :
    r.first e ≤ r.last ∧
    (∀ k < r.first e, Data.threshold ((r.tests k).T / 2) (sizeAt u e) ≤
      afterRadius r.last r.tests k (birth e) (endpoint u e)) ∧
    Data.threshold (r.tests (r.first e)).T (sizeAt u e) ≤
      (r.tests (r.first e)).R (birth e) (endpoint u e) ∧
    afterRadius r.last r.tests (r.first e) (birth e) (endpoint u e) <
      Data.threshold ((r.tests (r.first e)).T / 2) (sizeAt u e) ∧
    Check.Enough ((r.tests (r.first e)).T / 2)
      (RadiusGeom.accepted (distance (bounded u))
        ((List.range (r.first e+1)).map r.tests).reverse (birth e) (endpoint u e)
        (Data.threshold ((r.tests (r.first e)).T / 2) (sizeAt u e))) :=
  (r.run.firstCrossing (birth e) (endpoint u e)
    (size_bounds u e).1 (r.scales.upper e.1)).choose_spec

theorem valid : r.first e ≤ r.last := (r.first_spec e).1

def Medium : Prop :=
  (r.tests (r.first e)).R (birth e) (endpoint u e) ≤
    (K (r.tests (r.first e)).T + 192) * sizeAt u e

def Same : Prop := ¬ r.Medium e ∧ r.first e = r.first (opposite e)
def Mixed : Prop := ¬ r.Medium e ∧ r.first e < r.first (opposite e)

def mark : Table.Mark n (Active p L) :=
  ⟨birth e, endpoint u e, endpoint u (opposite e), r.first e, r.idx e.1⟩

def raw (k : ℕ) := table (bounded u) r.B r.b r.tests k []

theorem weight (k : ℕ) : (r.raw k).weight (r.mark e) = sizeAt u e :=
  r.scales.dyadic e.1

theorem high (h : ¬ r.Medium e) :
    K (r.tests (r.first e)).T * sizeAt u e <
      (r.tests (r.first e)).R (birth e) (endpoint u (opposite e)) := by
  have d := (r.run.grid r.last le_rfl []).horizontal (r.first e) (r.valid e)
    (birth e) (endpoint u e) (endpoint u (opposite e))
  unfold Medium at h
  simp only [table] at d
  linarith only [d,near u e,lt_of_not_ge h]

theorem prior_small {k : ℕ} (hk : r.first e < k) (ht : k ≤ r.last) :
    (r.tests k).R (birth e) (endpoint u e) < sizeAt u e := by
  have z := (r.first_spec e).2.2.2.1
  rw [afterRadius, ite_eq_left (hk.trans_le ht)] at z
  exact lt_of_le_of_lt ((r.run.grid r.last le_rfl []).nested (birth e)
    (endpoint u e) (Nat.succ_le_of_lt hk) ht)
    (z.trans_le (Data.threshold_le (size_bounds u e).1 _))

theorem earlier_medium (h : r.first (opposite e) < r.first e) : r.Medium e := by
  by_contra large
  have small : (r.tests (r.first e)).R (birth e) (endpoint u (opposite e)) < sizeAt u e :=
    r.prior_small (opposite e) h (r.valid e)
  have ht : 2 ≤ (r.tests (r.first e)).T :=
    ((r.run.grid r.last le_rfl []).round _ (r.valid e)).1
  have one : 1 ≤ K (r.tests (r.first e)).T := by linarith only [bigK ht,bigD ht]
  exact (not_lt_of_ge (le_mul_of_one_le_left (size_bounds u e).1.le one))
    ((r.high e large).trans small)

theorem split : r.Medium e ∨ r.Same e ∨ r.Mixed e := by
  by_cases h : r.Medium e
  · exact Or.inl h
  rcases (le_of_not_gt (mt (r.earlier_medium e) h)).eq_or_lt with eq|lt
  · exact Or.inr (Or.inl ⟨h,eq⟩)
  · exact Or.inr (Or.inr ⟨h,lt⟩)

/-- The actual endpoints, actual scale and chronological tests satisfy all
seven crossing fields. Only x needs a successor test. y may hit at the last cut. -/
theorem crossing (h : r.Mixed e) :
    (r.raw (r.first (opposite e))).Crossing
      (afterRadius r.last r.tests (r.first (opposite e))) (r.mark e) := by
  have x := (r.first_spec e).2.2.2.1
  rw [afterRadius,ite_eq_left (h.2.trans_le (r.valid (opposite e)))] at x
  have y := (r.first_spec (opposite e)).2.2
  have a : (r.raw (r.first (opposite e))).T (r.mark e).early = (r.tests (r.first e)).T := by
    change (r.tests (min (r.first e) (r.first (opposite e)))).T = _
    rw [min_eq_left h.2.le]
  have b : (r.raw (r.first (opposite e))).T (r.raw (r.first (opposite e))).late =
      (r.tests (r.first (opposite e))).T := by
    rw [Table.T,min_self]; rfl
  constructor
  · rw [r.weight]; exact r.scales.upper e.1
  · exact h.2
  · rw [r.weight]; exact near u e
  · rw [r.weight,a]; exact lt_of_not_ge h.1
  · rw [r.weight,a]; exact x
  · rw [r.weight,b]; exact y.1
  · rw [r.weight,Table.U,b]; exact y.2.1

#print axioms first_spec
#print axioms earlier_medium
#print axioms split
#print axioms crossing
end Plan
end VisitSplit
end
