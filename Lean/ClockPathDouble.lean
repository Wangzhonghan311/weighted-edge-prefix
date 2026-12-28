import ClockPathVisit

/-! Lemma 8 for the actual finite set of physical pairs. Every row is
charged once per visited mark, even if there are infinitely many choices
of the two positions. The ordering of the visits is internal. -/
noncomputable section
namespace ClockPath
open ShiftGeom ShiftGeom.Steps EdgePrefix EdgePrefix.RealTree RunInput MetricGeom
open scoped Classical
set_option maxHeartbeats 1000000
variable {m n T : ℕ} {L B : ℝ} {p : RealTree.Price m n} {v : Fin n → Edge m}
  {X : Fin n → Active p L → ℝ} {u : UnitGroup v p L}

def H (T : ℕ) := GridGeom.D T ^ 2

theorem rank_pos (ht : 2 ≤ T) : 0 < GridGeom.G T := by
  have := GridGeom.g3 ht
  omega

def family (u : UnitGroup v p L) (ht : 2 ≤ T) : Family where
  B := L
  H := H T
  K := Finset.univ.sup (expAt u)
  base_pos := u.1
  H_pos := pow_pos (by linarith only [GridGeom.bigD ht]) 2

theorem resolution (u : UnitGroup v p L) (ht : 2 ≤ T) :
    2^84 * (16 * (family u ht).H) ≤ (2:ℝ)^(512 * GridGeom.G T) := by
  apply ShiftGeom.resolution_of_round (D := GridGeom.D T) (rank_pos ht)
    (by linarith only [GridGeom.bigD ht]) _ rfl
  have h : (T:ℝ) ≤ (2:ℝ)^(Nat.clog 2 T) := by
    exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) T
  calc
    _ ≤ (2:ℝ)^30 * ((2:ℝ)^(Nat.clog 2 T))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 4) (by positivity)
    _ = (2:ℝ)^(30+Nat.clog 2 T*4) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by
      have := Nat.clog_pos (b := 2) (by decide) ht
      unfold GridGeom.G
      omega)

theorem endpoints (u : UnitGroup v p L) (e : Ends v p L) :
    let x := ballAt u e
    let y := ballAt u (opposite e)
    let t := timeAt e
    2 * sizeAt u e < 5 * N t x y ∧ N t x y ≤ 64 * sizeAt u e ∧
      sizeAt u e ≤ 26624 * (MetricGeom.D t x y - MetricGeom.D (t-1) x y) := by
  obtain ⟨i,b⟩ := e
  cases b with
  | true => exact gain u i
  | false =>
    dsimp only
    rw [Marks.N_symm]
    unfold MetricGeom.D
    rw [rho_symm, rho_symm (observe (timeAt (i,false)-1) _)]
    exact gain u i

namespace Allocation
variable (a : Allocation p L B X) (r : Active p L)

theorem encode (ht : 2 ≤ T) (e : Ends v p L) (h : a.Twice u e r (H T)) :
    ∃ z : ShiftGeom.Mark (Ball n L),
      (a.schedule r).Witness (ShiftGeom.Prices.walk (a.path r)) (family u ht) z ∧
      z.k = expAt u e.1 ∧ z.birth = timeAt e ∧ z.marked = ballAt u e := by
  obtain ⟨⟨x,xl,xr,xd,xe⟩,⟨y,yl,yr,yd,ye⟩⟩ := h
  have k : expAt u e.1 ≤ (family u ht).K := Finset.le_sup (f := expAt u) (Finset.mem_univ e.1)
  obtain ⟨g,d,s⟩ := endpoints u e
  rcases le_total x y with xy | yx
  · exact ⟨⟨expAt u e.1,pre e.1.val.val,x,y,timeAt e,ballAt u e,ballAt u (opposite e),false⟩,
      ⟨k,⟨e.1.val.val,rfl,rfl,xl,yd⟩,xy,yr,xe,ye,g,d,s⟩,rfl,rfl,rfl⟩
  · obtain ⟨p,q,w⟩ := endpoints u (opposite e)
    rw [opposite_opposite] at p q w
    exact ⟨⟨expAt u e.1,pre e.1.val.val,y,x,timeAt e,ballAt u (opposite e),ballAt u e,true⟩,
      ⟨k,⟨e.1.val.val,rfl,rfl,yl,xd⟩,yx,xr,ye,xe,p,q,w⟩,rfl,rfl,rfl⟩

variable {s : Finset (Ends v p L)} {pick : Ends v p L → Ends v p L}

theorem row_bound (ht : 2 ≤ T) (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (es : Finset (Ends v p L)) (sub : es ⊆ s) (vis : ∀ e ∈ es, a.Twice u e r (H T)) :
    (∑ e ∈ es, sizeAt u e) ≤ 2^114 * (GridGeom.G T:ℝ) * (a.schedule r).length := by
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
  have h := ShiftGeom.Prices.from_prices (a.path r) (family u ht) (GridGeom.G T)
    (rank_pos ht) (resolution u ht) (l.map z) nd (by
      intro w hw
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
      exact ok e) (by
      intro w hw w' hw' ne same
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw'
      exact apart e f (fun h => ne (congrArg z h)) same)
  rw [GridGeom.total_map] at h
  change Cross.tot (Finset.univ : Finset ↥es).toList
    (fun e => (family u ht).b (z e).k) ≤ _ at h
  rw [GridGeom.Table.sum_rows] at h
  simp only [k] at h
  rw [← Finset.sum_coe_sort es (sizeAt u)]
  exact h

def twiceRows (u : UnitGroup v p L) (e : Ends v p L) (T : ℕ) : Finset (Active p L) :=
  Finset.univ.filter (fun i => a.Twice u e i (H T))

@[simp] theorem mem_twiceRows (e : Ends v p L) :
    r ∈ a.twiceRows u e T ↔ a.Twice u e r (H T) := by simp [twiceRows]

/-- Count *all* rows visiting both endpoints, with one bill per pair.
No choice of positions, ordering, separation, scale list or mesh is an input. -/
theorem double_bound (ht : 2 ≤ T) (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (es : Finset (Ends v p L)) (sub : es ⊆ s) :
    (∑ e ∈ es, ((a.twiceRows u e T).card:ℝ) * sizeAt u e) ≤
      2^114 * (GridGeom.G T:ℝ) * RadiusGeom.withTails B X := by
  have single (e : Ends v p L) : ((a.twiceRows u e T).card:ℝ) * sizeAt u e =
      ∑ i : Active p L, if a.Twice u e i (H T) then sizeAt u e else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp_rw [single]
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left a.total_length (by positivity :
    (0:ℝ) ≤ 2^114 * (GridGeom.G T:ℝ)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter]
  exact a.row_bound i ht sel _ ((Finset.filter_subset _ es).trans sub)
    (fun _ he => (Finset.mem_filter.mp he).2)

#print axioms encode
#print axioms row_bound
#print axioms double_bound
end Allocation
end ClockPath
end
