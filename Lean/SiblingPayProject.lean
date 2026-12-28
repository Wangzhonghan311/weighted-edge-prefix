import SiblingPayLower
noncomputable section
namespace EdgePrefix.RealTree.SiblingPay
open scoped Classical
set_option maxHeartbeats 1500000

variable {m n k j a : ℕ} {v : Fin n → Edge m} {p : Price m n} {L : ℝ}
  {E : Type} {r : Fin j → Fin k} {C w : E → Fin k → ℝ} {N : E → ℝ}
  {U : (Fin k → Bool) → StaticGeom.Point (Fin k)}

theorem pairing_move (q q' V : MetricGeom.Price a) (h : ∀ z, |V z| ≤ 2560) :
    pairing q V ≤ pairing q' V + 2560 * MetricGeom.gap q q' := by
  have e : pairing q V - pairing q' V = pairing (q - q') V := by
    simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  apply sub_le_iff_le_add'.mp
  rw [e]
  exact (le_abs_self _).trans (pairing_abs _ _ h)

/-- Projection is adjoint to pulling a test back to the very same terminal leaves. -/
theorem pairing_project (h : a ≤ n) (α β : ℝ) (X Y : MetricGeom.Price n)
    (V : MetricGeom.Price a) (W : MetricGeom.Price n)
    (eq : ∀ z, V (MetricGeom.ancestor h z) = W z) :
    pairing (MetricGeom.charge α β (MetricGeom.project h X) (MetricGeom.project h Y)) V =
      pairing (MetricGeom.charge α β X Y) W := by
  have push (Z : MetricGeom.Price n) : pairing (MetricGeom.project h Z) V = pairing Z W := by
    unfold pairing MetricGeom.project
    rw [MetricGeom.push_weight]
    exact Finset.sum_congr rfl fun z _ => by rw [eq]
  have lin {s : ℕ} (x y z : MetricGeom.Price s) :
      pairing (MetricGeom.charge α β x y) z = α * pairing x z - β * pairing y z := by
    simp only [pairing, MetricGeom.charge, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.mul_sum]
  rw [lin, lin X Y W, push X, push Y]

/-- One global path on each terminal leaf, shared by all retained depths. -/
def onLeaf (g : Fin k → Slice v p L) (V : (Fin k → Bool) → StaticGeom.Point (Fin k))
    (i : Fin k) (z : MetricGeom.Hist n) := V (path (depth g) (actual g) z) i

theorem projected_value (u : UnitGroup v p L) (f : Ends v p L → Ends v p L)
    {g : Fin k → Slice v p L} (hg : StrictMono (fun i => (g i).val))
    (P : StaticGeom.Payoff r C w N U) (i : Fin k) :
    value g U i ≤ pairing (MetricGeom.charge (v (g i).val).a (v (g i).val).c
      (ballAt u (f (g i,true))).val (ballAt u (f (g i,false))).val)
      (onLeaf g U i) + 2560 * err u f (g i) := by
  let h : depth g i + 1 ≤ n := (g i).val.isLt
  let V := test (depth g) (actual g) U i
  have eq : ∀ z, V (MetricGeom.ancestor h z) = onLeaf g U i z :=
    test_leaf (depth g) (actual g) (depth_mono hg) P i h
  rw [← pairing_project h _ _ _ _ V _ eq, Marks.Join.actual_error]
  exact pairing_move (actual g i) _ V (fun z => P.bounded _ _)

theorem err_nonneg (u : UnitGroup v p L) (f : Ends v p L → Ends v p L)
    (i : Slice v p L) : 0 ≤ err u f i := by
  rw [Marks.Join.actual_error]
  exact MetricGeom.gap_nonneg _ _

#print axioms pairing_project
#print axioms projected_value
end EdgePrefix.RealTree.SiblingPay
