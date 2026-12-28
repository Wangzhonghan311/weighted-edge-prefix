import SameChargeGrid
import ClockPathSupport
import RoundSampleGeom

/-! §7 and the medium-radius branch of §6 on the original oriented
marked set. No datum about sampling, paths, keys or geometry is required
beyond the concrete execution and the greedy marking certificate. -/
noncomputable section
namespace SameCharge
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom VisitSplit Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

namespace Stage
variable (q : Stage u) {s : Finset (Ends v p L)} {pick : Ends v p L → Ends v p L}

/-- Use the projection bounds from ClockPath, the original keys and their
multiplicity, and the deterministic transfer of the actual selections. -/
theorem light_transfer (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    RoundSample.LightGeometry q s q.keys ℕ :=
  RoundSample.light_geometric q sel q.keys (q.gridOK s) q.terminalPrice
    (RoundSample.restrict q _ _ _ ⟨q.light_fits s,q.light_anchors s,q.multiplicity s⟩)

/-- The diagonal includes all heavy and light marks, with equality. -/
theorem diagonal (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    ∃ a : RoundSample.Diag n L (Label p L) ℕ,
      Rounds.DiagOK a (1/(q.U:ℝ)) (RealTree.budget p L q.r.B) (G q.T:ℝ) ∧
        q.r.diagonal s q.i = a.heavy + a.light :=
  q.diagOK sel (q.light_transfer sel)

theorem same_bound (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    q.r.diagonal s q.i ≤ 2^205 * RealTree.budget p L q.r.B * (G q.T:ℝ) * (1/(q.U:ℝ)) := by
  obtain ⟨a,ok,eq⟩ := q.diagonal sel
  rw [eq]
  exact Rounds.diagonal a (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Nat.cast_nonneg _) (RoundSample.W_pos q.r) ok

end Stage
variable (r : Plan u) {s : Finset (Ends v p L)} {pick : Ends v p L → Ends v p L}

/-- Fixed label and residue types for the entire execution. -/
theorem same_geometry (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    RoundSample.SameGeometry r s (Stage.Label p L) ℕ := by
  intro i hi
  let q : Stage u := ⟨r,i,hi⟩
  exact ⟨q.keys,q.gridOK s,q.light_transfer sel⟩

/-- Both components in exactly the units and order of the shared book. -/
theorem charges (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick) :
    ∃ a : ℕ → RoundSample.Diag n L (Stage.Label p L) ℕ,
      RoundSample.SameOK r s a ∧
      ∀ i ∈ r.ids, r.medium s i ≤ 2^126 * RealTree.budget p L r.B *
        Rounds.scale (RoundSample.book r s) i := by
  obtain ⟨a,h⟩ := RoundSample.same_all r s sel (same_geometry r sel)
  exact ⟨a,h,fun _ hi => medium_table r sel hi⟩

#print axioms Stage.light_transfer
#print axioms Stage.diagonal
#print axioms Stage.same_bound
#print axioms same_geometry
#print axioms charges
end SameCharge
