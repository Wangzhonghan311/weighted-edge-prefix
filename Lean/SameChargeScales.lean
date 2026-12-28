import SameChargeMultiplicity

/-! Scale counting at a single position. The residue is computed from the
original exponent, so it agrees with the one used by HitSlice. -/
noncomputable section
namespace SameCharge
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom VisitSplit Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

namespace Stage
variable (q : Stage u) {e c : Ends v p L} {l j : Active p L} {x y : ℝ}

open ShiftGeom.Steps (pre)

def residue (e : Ends v p L) := expAt u e.1 % HitSlice.J q.T

theorem ratio_large : (2:ℝ)^89 * (q.d+66) < HitSlice.ratio q.T := by
  have h : (2:ℝ)^84 * (16*(q.d^2)) ≤ HitSlice.ratio q.T := ClockPath.resolution u q.t2
  have d' : 2*(q.d+66) < q.d^2 := by nlinarith only [q.dlarge]
  linarith only [h,d']

theorem wide (sm : sizeAt u c < sizeAt u e) (cls : q.residue e = q.residue c) :
    (q.d+66)*sizeAt u c < sizeAt u e / 2^89 := by
  have lt := HitSlice.exp_lt sm
  have dv : HitSlice.J q.T ∣ expAt u c.1 - expAt u e.1 :=
    (Nat.modEq_iff_dvd' lt.le).mp cls
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have ratio : HitSlice.ratio q.T * sizeAt u c ≤ sizeAt u e :=
    HitSlice.scaled (A := e) (C := c) (j := HitSlice.J q.T) (by omega)
  have bound := mul_lt_mul_of_pos_right q.ratio_large (size_bounds u c).1
  linarith only [ratio,bound]

theorem before (he : q.Inside e l x) (hc : q.Inside c l x)
    (sm : sizeAt u c < sizeAt u e) (cls : q.residue e = q.residue c) :
    timeAt e < timeAt c := by
  by_contra! bad
  have st : ClockPath.start c ≤ ClockPath.start e := ClockPath.birth_mono
    (show c.1.val.val ≤ e.1.val.val by unfold timeAt at bad; omega)
  have lag_le : q.lag e l x ≤ q.lag c l x := sub_le_sub le_rfl (q.mono l st)
  linarith only [(q.active he).lower,lag_le,(q.active hc).upper,q.wide sm cls,(size_bounds u c).1]

theorem separated (he : q.Inside e l x) (hc : q.Inside c l x)
    (sm : sizeAt u c < sizeAt u e) (cls : q.residue e = q.residue c) :
    Disjoint (q.pending e x) (q.pending c x) := by
  apply disjoint_left.mpr
  intro j je jc
  have ord := q.before he hc sm cls
  have far := (q.other he je).far
  have near' := (MetricGeom.N_mono ord.le _ _).trans (q.other hc jc).dist
  have comp := ntri (timeAt e) (ballAt u (q.center e)) (q.z l x) (q.z j x)
  linarith only [far,near',comp,(q.active he).close,q.wide sm cls,(size_bounds u e).1]

theorem rank_ratio : q.T ≤ 3*q.U := by
  have g := q.t2
  change q.T ≤ 3*(q.T/2)
  omega

/-- Only the smaller representatives are put in the common strict ball.
Its strict population bound even excludes a thirteenth representative. -/
theorem stack {I : Type} (s : Finset I) (rep : I → Ends v p L)
    (inside : ∀ b ∈ s, q.Inside (rep b) l x)
    (uniq : ∀ b ∈ s, ∀ f ∈ s, sizeAt u (rep b) = sizeAt u (rep f) → b = f)
    (cls : ∀ b ∈ s, ∀ f ∈ s, q.residue (rep b) = q.residue (rep f)) :
    s.card ≤ 12 := by
  by_cases ne : s.Nonempty
  · obtain ⟨a,ha,maximal⟩ := exists_max_image s (fun b => sizeAt u (rep b)) ne
    let rest := s.erase a
    let pendingRows (b : I) := q.pending (rep b) x
    have mem (b) (hb : b ∈ rest) : b ∈ s := (mem_erase.mp hb).2
    have separate : (rest : Set I).PairwiseDisjoint pendingRows := by
      intro b hb f hf diff
      have h := mem b hb
      have k := mem f hf
      rcases lt_or_gt_of_ne (mt (uniq b h f k) diff) with sm|sm
      · exact (q.separated (inside f k) (inside b h) sm (cls f k b h)).symm
      · exact q.separated (inside b h) (inside f k) sm (cls b h f k)
    have sub : rest.biUnion pendingRows ⊆ q.ball (rep a) l := by
      intro j hj
      obtain ⟨b,hb,jb⟩ := mem_biUnion.mp hj
      have h := mem b hb
      have sm := lt_of_le_of_ne (maximal b h) (mt (uniq b h a ha) (mem_erase.mp hb).1)
      have ord := q.before (inside a ha) (inside b h) sm (cls a ha b h)
      exact q.in_ball (inside a ha) (inside b h) jb sm ord.le
    have bd := (card_le_card sub).trans_lt (q.population (rep a) l)
    rw [card_biUnion separate] at bd
    have many : rest.card * q.U ≤ 4 * (∑ b ∈ rest, (pendingRows b).card) := by
      rw [mul_sum,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro b hb
      have h := inside b (mem b hb)
      exact q.many_pending h.light (q.active h).early
    have fewer : rest.card * q.U < 12*q.U := by
      have := q.rank_ratio
      omega
    have lt : rest.card < 12 := Nat.lt_of_mul_lt_mul_right fewer
    unfold rest at lt
    rw [card_erase_of_mem ha] at lt
    omega
  · simp [not_nonempty_iff_eq_empty.mp ne]

#print axioms wide
#print axioms before
#print axioms separated
#print axioms stack
end Stage
end SameCharge
