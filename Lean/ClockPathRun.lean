import ClockPathBoards

/-! The single input is the actual RunInput execution. The assigned
lengths, parameters, clipped delays and positions are derived from its tests.
For a later test the delay can be requested at any earlier large radius. -/
noncomputable section
namespace ClockPath
open ShiftGeom.Steps EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 1100000

variable {m n i j k : ℕ} {L B b : ℝ} {p : RealTree.Price m n} {v : Fin n → Edge m}
  {u : UnitGroup v p L} {idx : Slice v p L → ℕ}
  {tests : ℕ → RadiusGeom.Test n (Active p L)}
  (sc : Scales u B b idx) (run : Execution (bounded u) B b j tests) (hi : i ≤ j)

include run hi in
theorem rank : 2 ≤ (tests i).T :=
  ((run.grid i hi []).round i le_rfl).1

include run hi in
theorem control :
    (∀ t r, 3 * steps p L t r ≤ (tests i).X t r) ∧
    RadiusGeom.withTails B (tests i).X ≤ 8 * RealTree.budget p L B := by
  have h := (run.grid i hi []).history (by simp [RunInput.table])
  have c := (h.control _ le_rfl).next (h.rank_all _) (h.step _ le_rfl)
  rw [← RunInput.budget_eq]
  exact ⟨c.dominates,c.tails⟩

include sc run hi in
theorem allocation : Allocation p L B (tests i).X :=
  Allocation.of_three (bounded u) u.1 sc.top.le sc.cap (control (u := u) run hi).1

variable {s : Finset (Ends v p L)} {pick : Ends v p L → Ends v p L}

theorem bill (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (es : Finset (Ends v p L)) (sub : es ⊆ s) :
    (∑ e ∈ es, (((allocation sc run hi).twiceRows u e (tests i).T).card:ℝ) * sizeAt u e) ≤
      2^117 * (GridGeom.G (tests i).T:ℝ) * RealTree.budget p L B := by
  apply ((allocation sc run hi).double_bound (rank (u := u) run hi) sel es sub).trans
  have lim := mul_le_mul_of_nonneg_left (control (u := u) run hi).2
    (show (0:ℝ) ≤ 2^114 * (GridGeom.G (tests i).T:ℝ) by positivity)
  exact lim.trans (by exact le_of_eq (by ring))

/-- The actual list, exact rank, total length, heavy bill and certificates
used by the diagonal, with no hypotheses about paths or witnesses. -/
theorem diagonal_rows (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (es : Finset (Ends v p L)) (sub : es ⊆ s)
    (many : ∀ e ∈ es, (tests i).T / 2 ≤
      2 * ((allocation sc run hi).twiceRows u e (tests i).T).card) :
    ∃ rs : List (PhysicalRow n L),
      (∀ t ∈ rs, Double.Certified (1/2^72) (GridGeom.G (tests i).T:ℝ) t) ∧
      Cross.tot rs Double.Row.length ≤ 4 * RadiusGeom.withTails B (tests i).X ∧
      RadiusGeom.withTails B (tests i).X ≤ 8 * RealTree.budget p L B ∧
      (((tests i).T/2 : ℕ):ℝ) * (∑ e ∈ es, sizeAt u e) ≤ 2 * Cross.tot rs Double.bill := by
  obtain ⟨rs,cert,len,twice⟩ :=
    (allocation sc run hi).heavy_boards (rank (u := u) run hi) sel es sub many
  exact ⟨rs,cert,len,(control (u := u) run hi).2,twice⟩

/-- Keep the actual passing time on the common path, not just an
abstract witness at the right cost. -/
def Arrives (u : UnitGroup v p L) (e : Ends v p L) (r : Active p L)
    (a : Allocation p L B (tests i).X) (t : Fin (n+1)) : Prop :=
  ∃ c : Fin n, c.succ = t ∧ start e ≤ birth c.val ∧ birth c.val ≤ pre n ∧
    a.delay e r (birth c.val) ≤ GridGeom.D (tests i).T * (sizeAt u e / 2^112) ∧
    a.error u e r (birth c.val) ≤ 5 * (sizeAt u e / 2^112) ∧
    a.Visit u e r (H (tests i).T) (birth c.val)

variable (e : Ends v p L) {r : Active p L} {t : Fin (n+1)}

theorem arrive (high : GridGeom.K (tests i).T * sizeAt u e <
      (tests i).R e.1.val.succ (endpoint u e))
    (ik : i ≤ k)
    (ok : RadiusGeom.accepted (distance (bounded u))
      ((List.range (k+1)).map tests).reverse e.1.val.succ (endpoint u e)
      (GridGeom.Data.threshold ((tests k).T / 2) (sizeAt u e)) r t) :
    Arrives (tests := tests) (i := i) u e r (allocation sc run hi) t := by
  have ht := rank (u := u) run hi
  have hd := GridGeom.bigD ht
  have dp : 0 ≤ GridGeom.D (tests i).T := by linarith only [hd]
  have kp : 0 ≤ GridGeom.K (tests i).T := by linarith only [hd,GridGeom.bigK ht]
  have pos := (size_bounds u e).1
  let a := allocation sc run hi
  have threshold : GridGeom.Data.threshold ((tests k).T / 2) (sizeAt u e) ≤
      sizeAt u e / 2^112 :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have pass := ok.2.2.2 (tests i) (List.mem_reverse.mpr (List.mem_map.mpr
    ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le ik),rfl⟩))
  have lag := pass.lag.resolve_right (fun h => high.not_ge
    (h.trans (mul_le_mul_of_nonneg_left (GridGeom.Data.threshold_le pos _) kp)))
  have wait : RadiusGeom.span (tests i).X e.1.val.succ t r ≤
      GridGeom.D (tests i).T * (sizeAt u e / 2^112) :=
    lag.trans (mul_le_mul_of_nonneg_left threshold dp)
  have bd : GridGeom.D (tests i).T * (sizeAt u e / 2^112) ≤ H (tests i).T * sizeAt u e :=
    mul_le_mul (by unfold H; nlinarith only [hd]) (by linarith only [pos])
      (by positivity) (sq_nonneg _)
  have near := mul_le_mul_of_nonneg_left (ok.2.2.1.trans threshold) (by norm_num : (0:ℝ) ≤ 5)
  obtain ⟨c,eq,visit⟩ := a.visit_at_layer u e r ok.1 (wait.trans bd)
    (near.trans (by linarith only [pos]))
  subst t
  refine ⟨c,rfl,visit.1,visit.2.1,?_,?_,visit⟩
  · rw [a.delay_at_layer e r (Fin.succ_le_succ_iff.mp ok.1)]; exact wait
  · apply (MetricGeom.D_lower u.1 _ _ _).trans
    rw [a.distance_at_layer]
    exact near

theorem accepted_rows (high : GridGeom.K (tests i).T * sizeAt u e <
      (tests i).R e.1.val.succ (endpoint u e)) (ik : i ≤ k)
    (ok : Check.Enough ((tests k).T / 2) (RadiusGeom.accepted (distance (bounded u))
      ((List.range (k+1)).map tests).reverse e.1.val.succ (endpoint u e)
      (GridGeom.Data.threshold ((tests k).T / 2) (sizeAt u e)))) :
    Check.Enough ((tests k).T / 2) (fun r t =>
      Arrives (tests := tests) (i := i) u e r (allocation sc run hi) t) :=
  ok.weaken (fun _ _ h => arrive sc run hi e high ik h)

/-- A row passing the high-radius tests at both endpoints necessarily
occurs in the exact row set used for the bill. -/
theorem both {x y : Fin (n+1)}
    (one : Arrives (tests := tests) (i := i) u e r (allocation sc run hi) x)
    (two : Arrives (tests := tests) (i := i) u (opposite e) r (allocation sc run hi) y) :
    r ∈ (allocation sc run hi).twiceRows u e (tests i).T := by
  obtain ⟨c,_,_,_,_,_,hc⟩ := one
  obtain ⟨d,_,_,_,_,_,hd⟩ := two
  exact (Allocation.mem_twiceRows _ _ _).mpr ⟨⟨_,hc⟩,⟨_,hd⟩⟩

#print axioms allocation
#print axioms bill
#print axioms diagonal_rows
#print axioms arrive
#print axioms accepted_rows
#print axioms both
end ClockPath
end

