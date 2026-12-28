import SameChargeActive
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

def old := (q.r.tests q.i).R
def spent (l : Active p L) := Linear.atTime (fun k => q.X k l)
def rho (u : UnitGroup v p L) (t : Fin (n+1)) := distance (bounded u) t t
def ball (e : Ends v p L) (l : Active p L) :=
  RadiusGeom.ball (rho u (birth e)) (q.old (birth e)) l

theorem population (e : Ends v p L) (l : Active p L) : (q.ball e l).card < q.T := by
  have run := q.r.run.grid q.i q.valid []
  obtain ⟨_,pr⟩ := run.prior_run q.i le_rfl
  exact (pr.state run.motion).inv.population _ _

theorem horiz (t : Fin (n+1)) (l j : Active p L) :
    q.old t l - q.old t j ≤ rho u t l j :=
  (q.r.run.grid q.i q.valid []).horizontal q.i le_rfl t l j

theorem step_back (k : Fin n) (l j : Active p L) :
    rho u k.castSucc l j ≤ rho u k.succ l j + q.X k l + q.X k j := by
  have mo := RunInput.motion (bounded u) u.1 q.r.scales.top.le
  have b := mo.backward k k.succ le_rfl l j
  have f := mo.forward k.castSucc k.succ (Fin.castSucc_lt_succ.le) l j
  have m := RadiusGeom.span_mono (dom q.r q.valid) k.castSucc k.succ j
  rw [RadiusGeom.span_left (q.r.tests q.i).X _ le_rfl,RadiusGeom.span_self,zero_add] at m
  exact f.trans (add_le_add (b.trans (add_le_add le_rfl (dom q.r q.valid k l))) m)

theorem share (k : Fin n) (l j : Active p L)
    (near' : 8*rho u k.succ l j < q.old k.succ l) : q.X k j ≤ q.d*q.X k l := by
  have s := ((raw_history q.r q.valid).step q.i le_rfl).step k
  have b := s.neighbor l j near'
  change q.X k j ≤ D (q.r.tests (min q.i q.i)).T * q.X k l at b
  rw [min_self] at b
  exact b

/-- A backward induction with the radius drop built into the coefficient.
All comparisons use the strict ball at the end of the step. -/
theorem reverse_rows (l j : Active p L) {t w : Fin (n+1)} (tw : t ≤ w)
    (room : 8*rho u w l j + (9+8*q.d)*(q.spent l w - q.spent l t) < q.old t l) :
    8*rho u t l j < q.old t l ∧
    rho u t l j ≤ rho u w l j + (1+q.d)*(q.spent l w - q.spent l t) := by
  induction t using Fin.reverseInduction with
  | last =>
    rw [Fin.last_le_iff.mp tw] at room ⊢
    simp only [sub_self,mul_zero,add_zero] at room ⊢
    exact ⟨room,le_rfl⟩
  | cast k ih =>
    rcases tw.eq_or_lt with eq|lt
    · rw [eq] at room ⊢
      simp only [sub_self,mul_zero,add_zero] at room ⊢
      exact ⟨room,le_rfl⟩
    have kw : k.succ ≤ w := lt
    have step : q.spent l k.succ = q.spent l k.castSucc + q.X k l := Linear.next _ _
    have nn : 0 ≤ q.X k l := q.a.nonneg l k
    have drop : q.old k.castSucc l ≤ q.old k.succ l + q.X k l :=
      (((raw_history q.r q.valid).step q.i le_rfl).step k).lower l
    have sm := mul_nonneg q.dpos.le nn
    have rest : 8*rho u w l j + (9+8*q.d)*(q.spent l w - q.spent l k.succ) < q.old k.succ l := by
      rw [step]
      linarith only [room,drop,nn,sm]
    obtain ⟨ne,bd⟩ := ih kw rest
    rw [step] at bd
    have r : rho u k.castSucc l j ≤ rho u w l j +
        (1+q.d)*(q.spent l w - q.spent l k.castSucc) := by
      linarith only [q.step_back k l j,q.share k l j ne,bd]
    have mono : q.spent l k.castSucc ≤ q.spent l w :=
      Linear.mono _ (q.a.nonneg l) lt.le
    exact ⟨by linarith only [r,room,mono],r⟩

theorem from_birth (e : Ends v p L) (l : Active p L)
    (lo : ClockPath.start e ≤ x) (hi : x ≤ pre n) :
    MetricGeom.N (timeAt e) (Z u (birth e) l) (q.z l x) ≤ q.lag e l x := by
  have m := q.a.motion l (i := e.1.val.val) (x := ClockPath.start e) le_rfl lo hi
  unfold ClockPath.start at m
  rw [q.a.at_layer] at m
  exact m

theorem initial (h : q.Inside e l x) :
    K q.T * sizeAt u e - 3*(q.d+65)*sizeAt u e < q.old (birth e) l := by
  have a := q.active h
  have d := q.from_birth e l a.begin_at a.end_at
  rw [Marks.N_symm] at d
  have p' := ntri (timeAt e) (ballAt u e) (ballAt u (q.center e)) (q.z l x)
  have m := ntri (timeAt e) (ballAt u e) (q.z l x) (Z u (birth e) l)
  have upper := MetricGeom.D_upper u.1 (timeAt e) (ballAt u e) (Z u (birth e) l)
  have hz := q.horiz (birth e) (endpoint u e) l
  change q.old _ _ - q.old _ _ ≤ MetricGeom.D (timeAt e) (Z u (birth e) (endpoint u e))
    (Z u (birth e) l) at hz
  rw [show Z u (birth e) (endpoint u e) = ballAt u e from ball_eq u e] at hz
  have high : K q.T * sizeAt u e < q.old (birth e) (endpoint u e) :=
    (q.high_side h.light.1.1 h.light.1.2 true).2
  linarith only [m,d,p',upper,hz,high,a.upper,a.close,q.center_gap e,(size_bounds u e).1]

theorem terminal (h : q.Inside c l x) (hj : j ∈ q.pending c x) :
    rho u (birth c) l j ≤ 3*(3*q.d+66)*sizeAt u c := by
  have a := q.active h
  have b := q.other h hj
  have hl := q.from_birth c l a.begin_at a.end_at
  have hr := q.from_birth c j a.begin_at a.end_at
  rw [Marks.N_symm] at hr
  have m := ntri (timeAt c) (Z u (birth c) l) (q.z l x) (Z u (birth c) j)
  have w := ntri (timeAt c) (q.z l x) (q.z j x) (Z u (birth c) j)
  apply (MetricGeom.D_upper u.1 (timeAt c) (Z u (birth c) l) (Z u (birth c) j)).trans
  linarith only [m,w,hl,hr,a.upper,b.upper,b.dist]

theorem space : 8*(3*(3*q.d+66)) + (9+8*q.d)*q.d + 3*(q.d+65) ≤ K q.T := by
  change _ ≤ q.d ^ 4
  have d := q.dlarge
  have sq : 100*q.d ≤ q.d^2 := by nlinarith only [d]
  have p' : 100 ≤ q.d^2 := by linarith only [sq,d]
  nlinarith only [sq,d,mul_le_mul_of_nonneg_right p' (sq_nonneg q.d)]

theorem in_ball (a : q.Inside e l x) (b : q.Inside c l x) (hj : j ∈ q.pending c x)
    (small : sizeAt u c < sizeAt u e) (ord : timeAt e ≤ timeAt c) :
    j ∈ q.ball e l := by
  have t := (q.terminal b hj).trans (mul_le_mul_of_nonneg_left small.le
    (by linarith only [q.dpos]))
  have st : e.1.val ≤ c.1.val := by unfold timeAt at ord; omega
  have lag' : q.spent l (birth c) - q.spent l (birth e) ≤ q.d * sizeAt u e := by
    rw [show q.spent l (birth c) - q.spent l (birth e) =
        RadiusGeom.span q.X e.1.val.succ c.1.val.succ l from
        ClockPath.span_diff q.X (Fin.succ_le_succ_iff.mpr st) l,← q.a.span l st]
    exact (sub_le_sub (q.mono l (q.active b).begin_at) le_rfl).trans (q.active a).upper
  have g := mul_le_mul_of_nonneg_left lag' (show 0 ≤ 9+8*q.d by linarith only [q.dpos])
  have k := mul_le_mul_of_nonneg_right q.space (size_bounds u e).1.le
  have room : 8*rho u (birth c) l j + (9+8*q.d)*(q.spent l (birth c)-q.spent l (birth e)) <
      q.old (birth e) l := by linarith only [q.initial a,t,g,k]
  have d := (q.reverse_rows l j (t := birth e) (w := birth c) ord room).1
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have nn : 0 ≤ rho u (birth e) l j :=
    (RunInput.motion (bounded u) u.1 q.r.scales.top.le).dist _ _ le_rfl _ _
  change rho u (birth e) l j < q.old (birth e) l
  linarith only [d,nn]

#print axioms reverse_rows
#print axioms in_ball
end Stage
end SameCharge
