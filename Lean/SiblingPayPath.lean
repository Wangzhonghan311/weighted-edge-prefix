import SiblingPayPlan
import MarksJoin
noncomputable section
namespace EdgePrefix.RealTree.SiblingPay
open scoped Classical
open MetricGeom (ancestor child)
set_option maxHeartbeats 1200000
variable {k j n a : ℕ} {E : Type}
variable {g : Fin j → Fin k} {C w : E → Fin k → ℝ} {N : E → ℝ}
  {U : (Fin k → Bool) → StaticGeom.Point (Fin k)}

/-- The larger of the two signed prices receives the positive branch.
This is a decision at each parent separately. -/
def orient (q : MetricGeom.Price (a+1)) (z : MetricGeom.Hist (a+1)) : Bool :=
  if q (child (Fin.tail z) false) ≤ q (child (Fin.tail z) true) then z 0 else !(z 0)

theorem orient_child (q : MetricGeom.Price (a+1)) (z : MetricGeom.Hist a) (c : Bool) :
    orient q (child z c) =
      if q (child z false) ≤ q (child z true) then c else !c := by
  have ht : Fin.tail (child z c) = z := by simp [MetricGeom.child]
  have hz : child z c 0 = c := by simp [MetricGeom.child]
  unfold orient
  rw [ht, hz]

variable (τ : Fin k → ℕ) (Q : ∀ i, MetricGeom.Price (τ i + 1))

/-- Only retained bits already visible at this node matter. -/
def path {r : ℕ} (z : MetricGeom.Hist r) : Fin k → Bool :=
  fun i => if h : τ i + 1 ≤ r then orient (Q i) (ancestor h z) else false

theorem path_current (i : Fin k) (z : MetricGeom.Hist (τ i + 1)) :
    path τ Q z i = orient (Q i) z := by
  have idz : ancestor (le_refl _) z = z := by
    funext l
    unfold ancestor
    congr 1
    apply Fin.ext
    simp
  rw [path, dite_eq_left (le_refl _), idz]

theorem path_earlier {s r : ℕ} (h : s ≤ r) (z : MetricGeom.Hist r)
    (l : Fin k) (hl : τ l + 1 ≤ s) :
    path τ Q (ancestor h z) l = path τ Q z l := by
  rw [path, path, dite_eq_left hl, dite_eq_left (hl.trans h)]
  exact congrArg (orient (Q l)) (congrFun (MetricGeom.ancestor_comp hl h) z)

theorem path_siblings (hτ : StrictMono τ) (i : Fin k) (z : MetricGeom.Hist (τ i))
    (c d : Bool) :
    StaticGeom.Past i (path τ Q (child z c)) (path τ Q (child z d)) := by
  intro l hl
  have eq (b : Bool) : path τ Q z l = path τ Q (child z b) l := by
    simpa only [MetricGeom.ancestor_child] using
      path_earlier τ Q (Nat.le_succ (τ i)) (child z b) l (hτ hl)
  exact (eq c).symm.trans (eq d)

def test (V : (Fin k → Bool) → StaticGeom.Point (Fin k))
    (i : Fin k) (z : MetricGeom.Hist (τ i + 1)) := V (path τ Q z) i

theorem test_leaf (hτ : StrictMono τ) (P : StaticGeom.Payoff g C w N U)
    (i : Fin k) (h : τ i + 1 ≤ n) (z : MetricGeom.Hist n) :
    test τ Q U i (ancestor h z) = U (path τ Q z) i := by
  apply P.causal
  intro l hl
  exact path_earlier τ Q h z l (Nat.succ_le_succ (hτ.monotone hl))

theorem real_siblings (hτ : StrictMono τ) (P : StaticGeom.Payoff g C w N U)
    (i : Fin j) (z : MetricGeom.Hist (τ (g i))) :
    let q := Q (g i)
    let V := test τ Q U (g i)
    |q (child z true) - q (child z false)| - 7/4 * |q (child z true) + q (child z false)| ≤
      q (child z true) * V (child z true) + q (child z false) * V (child z false) := by
  dsimp only
  have now (c : Bool) := (path_current τ Q (g i) (child z c)).trans
    (orient_child (Q (g i)) z c)
  by_cases h : Q (g i) (child z false) ≤ Q (g i) (child z true)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact P.siblings i _ _ (path_siblings τ Q hτ (g i) z true false)
      (by simpa only [ite_eq_left h] using now true) (by simpa only [ite_eq_left h] using now false) _ _
  · have e := P.siblings i _ _ (path_siblings τ Q hτ (g i) z false true)
      (by simpa only [ite_eq_right h, Bool.not_false] using now false)
      (by simpa only [ite_eq_right h, Bool.not_true] using now true)
      (Q (g i) (child z false)) (Q (g i) (child z true))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),
      add_comm (Q (g i) (child z true)), add_comm (_ * _)]
    exact e

def pairing {r : ℕ} (q V : MetricGeom.Price r) := ∑ z, q z * V z

theorem good_pair (hτ : StrictMono τ) (P : StaticGeom.Payoff g C w N U) (i : Fin j) :
    MetricGeom.jump (Q (g i)) - 7/4 * MetricGeom.mass (MetricGeom.down (Q (g i))) ≤
      pairing (Q (g i)) (test τ Q U (g i)) := by
  unfold pairing MetricGeom.jump MetricGeom.mass
  rw [MetricGeom.sum_children (fun z => Q (g i) z * test τ Q U (g i) z),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [MetricGeom.down_apply]
  exact real_siblings τ Q hτ P i z

theorem pairing_abs {r : ℕ} (q V : MetricGeom.Price r) (h : ∀ z, |V z| ≤ 2560) :
    |pairing q V| ≤ 2560 * MetricGeom.mass q := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold MetricGeom.mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)

#print axioms test_leaf
#print axioms real_siblings
#print axioms good_pair
end EdgePrefix.RealTree.SiblingPay
