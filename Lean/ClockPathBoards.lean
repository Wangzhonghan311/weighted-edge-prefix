import ClockPathDouble

/-! Return the actual certified row list, in addition to the numerical
estimate. This is the evidence expected by Engine.DiagOK. -/
noncomputable section
namespace ClockPath
open ShiftGeom ShiftGeom.Steps EdgePrefix EdgePrefix.RealTree RunInput MetricGeom
open scoped Classical
set_option maxHeartbeats 1200000
variable {m n T : ℕ} {L B : ℝ} {p : RealTree.Price m n} {v : Fin n → Edge m}
  {X : Fin n → Active p L → ℝ} {u : UnitGroup v p L}

abbrev PhysicalRow (n : ℕ) (L : ℝ) :=
  Double.Row (ShiftGeom.Mark (Ball n L)) ℕ ℕ (Ball n L) ℝ

namespace Allocation
variable (a : Allocation p L B X) (r : Active p L)
variable {s : Finset (Ends v p L)} {pick : Ends v p L → Ends v p L}

theorem board (ht : 2 ≤ T) (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (es : Finset (Ends v p L)) (sub : es ⊆ s) (vis : ∀ e ∈ es, a.Twice u e r (H T)) :
    ∃ b : Board (Ball n L), b.g = GridGeom.G T ∧
      b.row.length = (a.schedule r).length ∧
      Double.bill b.row = ∑ e ∈ es, sizeAt u e := by
  choose z ok k depth mark using fun e : ↥es => a.encode r ht e.val (vis e.val e.property)
  have apart (e f : ↥es) (ne : e ≠ f) (eq : (z e).k = (z f).k) :
      ShiftGeom.theta * (family u ht).b (z e).k <
        N (min (z e).birth (z f).birth) (z e).marked (z f).marked := by
    rw [k e, k f] at eq
    rw [depth, depth, mark, mark, k]
    apply sel.sep_min e.val (sub e.property) f.val (sub f.property)
      (fun h => ne (Subtype.ext h))
    unfold sizeAt scaleAt
    rw [eq]
  have inj : Function.Injective z := by
    intro e f eq
    by_contra ne
    have h := apart e f ne (congrArg ShiftGeom.Mark.k eq)
    rw [eq, N, gap_self] at h
    exact (mul_pos Marks.theta_pos ((family u ht).b_pos (z f).k)).not_ge h.le
  let l := (Finset.univ : Finset ↥es).toList
  have nd : (l.map z).Nodup := (Finset.nodup_toList _).map inj
  let b := Steps.assemble (family u ht) (ShiftGeom.Prices.walk (a.path r)) (GridGeom.G T)
    (rank_pos ht) (resolution u ht) (l.map z) nd (by
      intro w hw
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
      exact ok e) (by
      intro w hw w' hw' ne same
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw'
      exact apart e f (fun h => ne (congrArg z h)) same)
  refine ⟨b,rfl,rfl,?_⟩
  change Cross.tot (l.map z) (fun w => (family u ht).b w.k) = _
  rw [GridGeom.total_map, GridGeom.Table.sum_rows]
  simp only [k]
  rw [← Finset.sum_coe_sort es (sizeAt u)]
  rfl

theorem boards (ht : 2 ≤ T) (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (es : Finset (Ends v p L)) (sub : es ⊆ s) :
    ∃ rs : List (PhysicalRow n L),
      (∀ t ∈ rs, Double.Certified (1/2^72) (GridGeom.G T:ℝ) t) ∧
      Cross.tot rs Double.Row.length ≤ 4 * RadiusGeom.withTails B X ∧
      Cross.tot rs Double.bill = ∑ e ∈ es, ((a.twiceRows u e T).card:ℝ) * sizeAt u e := by
  let ms := fun i => es.filter (fun e => a.Twice u e i (H T))
  choose b g len pay using fun i => a.board i ht sel (ms i) ((Finset.filter_subset _ es).trans sub)
    (fun _ he => (Finset.mem_filter.mp he).2)
  refine ⟨(Finset.univ : Finset (Active p L)).toList.map (fun i => (b i).row),?_,?_,?_⟩
  · intro t ht'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht'
    rw [← g i]
    exact (b i).certified
  · rw [GridGeom.total_map, GridGeom.Table.sum_rows]
    simp only [len]
    have nn : 0 ≤ RadiusGeom.withTails B X := by
      have au := a.base
      exact add_nonneg (by positivity) (RadiusGeom.total_nonneg (fun k i => a.nonneg i k))
    exact a.total_length.trans (by linarith only [nn])
  · rw [GridGeom.total_map, GridGeom.Table.sum_rows]
    simp only [pay, ms, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl

theorem heavy_boards (ht : 2 ≤ T) (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (es : Finset (Ends v p L)) (sub : es ⊆ s)
    (many : ∀ e ∈ es, T / 2 ≤ 2 * (a.twiceRows u e T).card) :
    ∃ rs : List (PhysicalRow n L),
      (∀ t ∈ rs, Double.Certified (1/2^72) (GridGeom.G T:ℝ) t) ∧
      Cross.tot rs Double.Row.length ≤ 4 * RadiusGeom.withTails B X ∧
      ((T/2 : ℕ):ℝ) * (∑ e ∈ es, sizeAt u e) ≤ 2 * Cross.tot rs Double.bill := by
  obtain ⟨rs,cert,len,pay⟩ := a.boards ht sel es sub
  refine ⟨rs,cert,len,?_⟩
  rw [pay,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast many e he) (size_bounds u e).1.le

#print axioms board
#print axioms boards
#print axioms heavy_boards
end Allocation
end ClockPath
end
