module

public import Proof.SameChargeTime

@[expose] public section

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

@[simp] theorem center_size (e : Ends v p L) : sizeAt u (q.center e) = sizeAt u e := side_size _ _
@[simp] theorem center_time (e : Ends v p L) : timeAt (q.center e) = timeAt e := side_time _ _
@[simp] theorem center_start (e : Ends v p L) : ClockPath.start (q.center e) = ClockPath.start e :=
  side_start _ _
theorem center_gap (e : Ends v p L) :
    MetricGeom.N (timeAt e) (ballAt u e) (ballAt u (q.center e)) ≤ 64 * sizeAt u e := by
  unfold center side
  split
  · rw [MetricGeom.N,MetricGeom.gap_self]
    exact mul_nonneg (by norm_num) (size_bounds u e).1.le
  · exact gap64 u e

theorem end_cost (he : q.High e) (hl : l ∈ group q.r e) (hx : x ≤ q.finish e l) :
    q.lag e l x ≤ q.d*sizeAt u e := by
  have h := (q.witness he hl).2.2.1
  have f := (q.finish_spec e l).2.2
  have p' := (size_bounds u e).1
  have b := mul_le_mul_of_nonneg_right q.dlarge p'.le
  unfold lag at *
  linarith only [h,f,q.mono l hx,b,p']

theorem post (he : q.High e) (hl : l ∈ group q.r e)
    (lo : q.visit e l ≤ x) (hi : x ≤ q.finish e l) :
    q.err e l x < sizeAt u e / 2^87 := by
  obtain ⟨a,_,_,b⟩ := q.witness he hl
  obtain ⟨_,c,f⟩ := q.finish_spec e l
  have t : q.err e l x - q.err e l (q.visit e l) ≤ q.valAt l x - q.valAt l (q.visit e l) :=
    (abs_le.mp (q.a.error_lip u e l a lo (hi.trans c))).2
  linarith only [t,b,q.mono l hi,f,(size_bounds u e).1]

theorem other_close (he : q.High e) (hl : l ∈ group q.r e)
    (lo : ClockPath.start e ≤ x) (hi : x ≤ q.finish e l) :
    q.err e l x ≤ (q.d+1)*sizeAt u e := by
  have bp := (size_bounds u e).1
  have nn := mul_nonneg q.dpos.le bp.le
  rcases le_total (q.visit e l) x with v'|v'
  · linarith only [q.post he hl v' hi,bp,nn]
  obtain ⟨_,ye,d',b⟩ := q.witness he hl
  have t : -(q.valAt l (q.visit e l) - q.valAt l x) ≤ q.err e l (q.visit e l) - q.err e l x :=
    (abs_le.mp (q.a.error_lip u e l lo v' ye)).1
  unfold lag at d'
  linarith only [t,b,d',q.mono l lo,bp,nn]

structure Inside (e : Ends v p L) (l : Active p L) (x : ℝ) : Prop where
  light : q.Light e
  done : l ∈ q.doneRows e
  lower : sizeAt u e / 2^89 ≤ q.valAt l x - q.valAt l (q.visit (q.center e) l)
  upper : q.valAt l x - q.valAt l (q.visit (q.center e) l) < sizeAt u e / 2^88

theorem chosen (he : q.Light e) (hl : l ∈ q.doneRows e) :
    q.High (q.center e) ∧ l ∈ group q.r (q.center e) ∧ q.finish (q.center e) l ≤ q.limit e :=
  ⟨q.high_side he.1.1 he.1.2 _, (mem_sdiff.mp (q.selected he _ (mem_filter.mp hl).1)).1,
    (mem_filter.mp hl).2⟩

structure ActiveAt (e : Ends v p L) (l : Active p L) (x : ℝ) : Prop where
  begin_at : ClockPath.start e ≤ x
  end_at : x ≤ pre n
  early : x < q.limit e
  lower : sizeAt u e / 2^89 ≤ q.lag e l x
  upper : q.lag e l x ≤ q.d*sizeAt u e
  close : MetricGeom.N (timeAt e) (ballAt u (q.center e)) (q.z l x) < sizeAt u e / 2^87

theorem active (h : q.Inside e l x) : q.ActiveAt e l x := by
  obtain ⟨high,hl,lim⟩ := q.chosen h.light h.done
  obtain ⟨_,last,f⟩ := q.finish_spec (q.center e) l
  rw [q.center_size] at f
  have lo : q.visit (q.center e) l ≤ x :=
    le_of_not_gt (fun bad => by linarith only [q.mono l bad.le,h.lower,(size_bounds u e).1])
  have hi : x < q.finish (q.center e) l :=
    lt_of_not_ge (fun bad => by linarith only [q.mono l bad,h.upper,f])
  have a := (q.witness high hl).1
  rw [q.center_start] at a
  refine ⟨a.trans lo,hi.le.trans last,hi.trans_le lim,?_,?_,?_⟩
  · unfold lag; linarith only [h.lower,q.mono l a]
  · simpa only [lag,q.center_start,q.center_size] using q.end_cost high hl hi.le
  · simpa only [err,q.center_time,q.center_size] using q.post high hl lo hi.le

structure OtherAt (e : Ends v p L) (l j : Active p L) (x : ℝ) : Prop where
  upper : q.lag e j x ≤ q.d*sizeAt u e
  far : sizeAt u e / 2^84 < MetricGeom.N (timeAt e) (ballAt u (q.center e)) (q.z j x)
  dist : MetricGeom.N (timeAt e) (q.z l x) (q.z j x) ≤ (q.d+66)*sizeAt u e

theorem other (h : q.Inside e l x) (hj : j ∈ q.pending e x) : q.OtherAt e l j x := by
  have ac := q.active h
  let f := ClockPath.opposite (q.center e)
  have opp : side e (!q.win e) = f := flip e _
  have high : q.High f := opp ▸ q.high_side h.light.1.1 h.light.1.2 (!q.win e)
  obtain ⟨mem,late⟩ := mem_filter.mp hj
  obtain ⟨gj,notd⟩ := mem_sdiff.mp (q.selected h.light _ mem)
  unfold groupOf at gj
  unfold endOf at late
  rw [opp] at gj late
  have no : ¬ q.a.Twice u (q.center e) j q.h := by
    have n : ¬ q.a.Twice u e j q.h := fun w => notd (mem_filter.mpr ⟨mem_univ _,w⟩)
    unfold center side
    split
    · exact n
    · exact fun t => n ((q.a.twice_symm u e j q.h).mp t)
  have sz : sizeAt u f = sizeAt u e := q.center_size e
  have st : ClockPath.start f = ClockPath.start e := q.center_start e
  have tm : timeAt f = timeAt e := q.center_time e
  have lagj := q.end_cost high gj late.le
  unfold lag at lagj
  rw [st,sz] at lagj
  refine ⟨lagj,?_,?_⟩
  · have d : q.a.delay (q.center e) j x ≤ q.h*sizeAt u (q.center e) := by
      change q.lag (q.center e) j x ≤ _
      rw [lag, q.center_start, q.center_size]
      exact lagj.trans (mul_le_mul_of_nonneg_right q.dh (size_bounds u e).1.le)
    have far := q.a.not_twice u (q.center e) j no (q.physical high gj)
      ((q.center_start e).le.trans ac.begin_at) ac.end_at d
    unfold ClockPath.Allocation.error at far
    rw [q.center_size,q.center_time] at far
    exact far
  · have upper := q.other_close high gj (st.le.trans ac.begin_at) late.le
    unfold err at upper
    rw [tm,sz] at upper
    have pair := gap64 u (q.center e)
    rw [q.center_size,q.center_time] at pair
    have near' := ac.close
    rw [Marks.N_symm] at near'
    have a := ntri (timeAt e) (q.z l x) (ballAt u (q.center e)) (q.z j x)
    have b := ntri (timeAt e) (ballAt u (q.center e)) (ballAt u f) (q.z j x)
    change MetricGeom.N (timeAt e) (ballAt u (q.center e)) (ballAt u f) ≤ _ at pair
    linarith only [a,b,near',pair,upper,(size_bounds u e).1]

end Stage
end SameCharge
