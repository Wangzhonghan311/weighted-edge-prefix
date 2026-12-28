import SameChargeMedium
import ClockPathVisit
noncomputable section
namespace SameCharge
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom VisitSplit Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

structure Stage (u : UnitGroup v p L) where
  r : Plan u
  i : ℕ
  valid : i ≤ r.last

def side (e : Ends v p L) (a : Bool) := if a then e else opposite e
theorem flip (e : Ends v p L) (a : Bool) :
    side e (!a) = ClockPath.opposite (side e a) := by
  cases a <;> simp [side,opposite,ClockPath.opposite]
@[simp] theorem side_size (e : Ends v p L) (a) : sizeAt u (side e a) = sizeAt u e := by
  cases a <;> rfl
@[simp] theorem side_time (e : Ends v p L) (a) : timeAt (side e a) = timeAt e := by
  cases a <;> rfl
@[simp] theorem side_start (e : Ends v p L) (a) : ClockPath.start (side e a) = ClockPath.start e := by
  cases a <;> rfl

theorem gap64 (u : UnitGroup v p L) (e : Ends v p L) :
    MetricGeom.N (timeAt e) (ballAt u e) (ballAt u (ClockPath.opposite e)) ≤ 64*sizeAt u e := by
  obtain ⟨t,b⟩ := e
  cases b
  · rw [Marks.N_symm]; exact (gain u t).2.1
  · exact (gain u t).2.1

namespace Stage
variable (q : Stage u) {e c : Ends v p L} {l j : Active p L} {x y : ℝ}

def T := rank q.r q.i
def U := num q.r q.i
def d := D q.T
def h := q.d^2
def X := (q.r.tests q.i).X
theorem a : ClockPath.Allocation p L q.r.B q.X :=
  ClockPath.Allocation.of_three (bounded u) u.1 q.r.scales.top.le q.r.scales.cap (dom q.r q.valid)
def valAt (l : Active p L) := (q.a.schedule l).value
def z (l : Active p L) := (q.a.path l).z
def lag (e : Ends v p L) (l : Active p L) (x : ℝ) := q.valAt l x - q.valAt l (ClockPath.start e)
def err (e : Ends v p L) (l : Active p L) (x : ℝ) := MetricGeom.N (timeAt e) (ballAt u e) (q.z l x)

theorem t2 : 2 ≤ q.T := rank_ge q.r q.i q.valid
theorem u1 : 0 < q.U := num_pos q.r q.i q.valid
theorem dlarge : 1024 ≤ q.d := bigD q.t2
theorem dpos : 0 < q.d := by linarith only [q.dlarge]
theorem dh : q.d ≤ q.h := by unfold h; nlinarith only [q.dlarge]
theorem mono (l : Active p L) : Monotone (q.valAt l) := (q.a.schedule l).clock.mono
theorem total : (∑ l, (q.a.schedule l).length) ≤ 8 * RealTree.budget p L q.r.B :=
  q.a.total_length.trans (tails q.r q.valid)

def High (e : Ends v p L) := q.r.first e = q.i ∧
  K q.T * sizeAt u e < (q.r.tests q.i).R (birth e) (endpoint u e)

theorem high_side (he : q.r.Same e) (hi : q.r.first e = q.i) (b : Bool) :
    q.High (side e b) := by
  cases b
  · refine ⟨he.2.symm.trans hi,?_⟩
    change K (q.r.tests q.i).T * sizeAt u e < (q.r.tests q.i).R _ _
    rw [← hi]
    exact q.r.high e he.1
  · refine ⟨hi,?_⟩
    change K (q.r.tests q.i).T * sizeAt u e < (q.r.tests q.i).R (birth e) (endpoint u e)
    rw [← hi]
    have b := lt_of_not_ge he.1
    linarith only [b,(size_bounds u e).1]

def tick (e : Ends v p L) (l : Active p L) : Fin n :=
  ⟨(whenAt q.r e l).val-1,by have := ClockPath.has_time l; have := (whenAt q.r e l).isLt; omega⟩
def visit (e : Ends v p L) (l : Active p L) := ShiftGeom.Steps.birth (q.tick e l).val

theorem witness (he : q.High e) (hl : l ∈ group q.r e) :
    ClockPath.start e ≤ q.visit e l ∧ q.visit e l ≤ ShiftGeom.Steps.pre n ∧
    q.lag e l (q.visit e l) ≤ q.d*(sizeAt u e/2^112) ∧
    q.err e l (q.visit e l) ≤ 5*(sizeAt u e/2^112) := by
  have t := (passed q.r he.1 hl).1
  have eq : (q.tick e l).succ = whenAt q.r e l := by
    apply Fin.ext
    simp only [tick,Fin.val_succ]
    change e.1.val.val + 1 ≤ (whenAt q.r e l).val at t
    exact Nat.sub_add_cancel (le_trans (Nat.succ_pos _) t)
  have st : e.1.val ≤ q.tick e l := Fin.succ_le_succ_iff.mp (eq.symm ▸ t)
  refine ⟨ClockPath.birth_mono st,ClockPath.birth_end _,?_,?_⟩
  · change q.a.delay e l (ShiftGeom.Steps.birth (q.tick e l).val) ≤ _
    rw [q.a.delay_at_layer e l st,eq]
    exact short q.r he.1 hl he.2
  · unfold err z visit
    rw [q.a.at_layer,eq]
    exact near q.r hl

theorem physical (he : q.High e) (hl : l ∈ group q.r e) :
    q.a.Visit u e l q.h (q.visit e l) := by
  obtain ⟨a,b,c,f⟩ := q.witness he hl
  have p' := (size_bounds u e).1
  refine ⟨a,b,c.trans ?_,f.trans ?_⟩
  · exact mul_le_mul q.dh (by linarith) (by positivity) (q.dpos.le.trans q.dh)
  · linarith only [p']

def finish (e : Ends v p L) (l : Active p L) :=
  (q.a.position l (q.tick e l) (d := sizeAt u e / 2^88)
    (by have := (size_bounds u e).1; positivity)
    (by have a : sizeAt u e ≤ q.r.B := q.r.scales.upper e.1
        linarith only [a,q.r.scales.top])).choose

theorem finish_spec (e : Ends v p L) (l : Active p L) :
    q.visit e l ≤ q.finish e l ∧ q.finish e l ≤ ShiftGeom.Steps.pre n ∧
    q.valAt l (q.finish e l) - q.valAt l (q.visit e l) = sizeAt u e / 2^88 := by
  have t := (q.a.position l (q.tick e l) (d := sizeAt u e / 2^88)
    (by have := (size_bounds u e).1; positivity)
    (by have a : sizeAt u e ≤ q.r.B := q.r.scales.upper e.1
        linarith only [a,q.r.scales.top])).choose_spec
  exact ⟨t.1,t.2.1,t.2.2.1⟩

def twice (e : Ends v p L) := univ.filter (fun l => q.a.Twice u e l q.h)
def Light (e : Ends v p L) := (q.r.Same e ∧ q.r.first e = q.i) ∧ 2*(q.twice e).card < q.U
def groupOf (e : Ends v p L) (b : Bool) := group q.r (side e b)
def endOf (e : Ends v p L) (b : Bool) := q.finish (side e b)

private theorem trim_rows {H : Type} {N : ℕ} (s : Bool → Finset H) (d : Finset H)
    (size : ∀ a, (s a).card = N) (few : 2*d.card < N)
    (both : ∀ i ∈ s true, i ∈ s false → i ∈ d) :
    ∃ r : Bool → Finset H, (∀ a, (r a).card = (N+1)/2) ∧
      (∀ a, ∀ j ∈ r a, j ∈ s a ∧ j ∉ d) ∧ Disjoint (r true) (r false) := by
  obtain ⟨r,c,h,z⟩ := trim s d size few both
  exact ⟨r,c,fun a _ hj => mem_sdiff.mp (h a hj),z⟩

theorem choose_stop (e : Ends v p L) :
    ∃ rows : Bool → Finset (Active p L), ∃ b t, q.Light e →
      (∀ k, rows k ⊆ q.groupOf e k \ q.twice e) ∧ Disjoint (rows true) (rows false) ∧
        Stopped rows (q.endOf e) q.U b t := by
  by_cases he : q.Light e
  · have high := q.high_side he.1.1 he.1.2
    obtain ⟨rows,card,sub,disj⟩ := trim_rows (q.groupOf e) (q.twice e)
      (fun k => group_card q.r _ q.i (high k).1) he.2
      (fun j x y => mem_filter.mpr ⟨mem_univ _,⟨_,q.physical (high true) x⟩,
        ⟨_,q.physical (high false) y⟩⟩)
    obtain ⟨b,t,st⟩ := stop rows (q.endOf e) q.u1 card
    exact ⟨rows,b,t,fun _ => ⟨fun k _ hj => mem_sdiff.mpr (sub k _ hj),disj,st⟩⟩
  · exact ⟨fun _ => ∅,true,0,fun h => (he h).elim⟩

def rows (e : Ends v p L) := (q.choose_stop e).choose
def win (e : Ends v p L) := (q.choose_stop e).choose_spec.choose
def limit (e : Ends v p L) := (q.choose_stop e).choose_spec.choose_spec.choose
def doneRows (e : Ends v p L) := doneAt (q.rows e (q.win e)) (q.endOf e (q.win e)) (q.limit e)
def pending (e : Ends v p L) (x : ℝ) :=
  waiting (q.rows e (!q.win e)) (q.endOf e (!q.win e)) x
def center (e : Ends v p L) := side e (q.win e)

theorem selected (he : q.Light e) (k : Bool) :
    q.rows e k ⊆ q.groupOf e k \ q.twice e :=
  ((q.choose_stop e).choose_spec.choose_spec.choose_spec he).1 k

theorem stopped (he : q.Light e) : Stopped (q.rows e) (q.endOf e) q.U (q.win e) (q.limit e) :=
  ((q.choose_stop e).choose_spec.choose_spec.choose_spec he).2.2

theorem many (he : q.Light e) : q.U ≤ 4*(q.doneRows e).card := (q.stopped he).enough

theorem many_pending (he : q.Light e) (hx : x < q.limit e) :
    q.U ≤ 4*(q.pending e x).card := (q.stopped he).pending x hx

#print axioms witness
#print axioms physical
#print axioms choose_stop
#print axioms many_pending
end Stage
end SameCharge
