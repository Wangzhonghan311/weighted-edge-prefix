import Motion
import RadiusGeomCheck
import RowMetric
import Observe

/-!
From a RealTree price array to the radius and grid constructions.
Entry t : Fin n has full depth t.val+1. Depth zero repeats the projection
of the first layer, so no fictitious initial motion is charged.
-/
noncomputable section
namespace RunInput
open EdgePrefix
open scoped Classical
variable {m n : ℕ} {p : RealTree.Price m n} {v : Fin n → Edge m} {L B b : ℝ}

/-- Each physical row appears once regardless of the number of times it attains L. -/
abbrev Active (p : RealTree.Price m n) (L : ℝ) := ↥(RealTree.active p L)

def root (p : RealTree.Price m n) (i : Fin m) : MetricGeom.Price 0 :=
  if h : 0 < n then MetricGeom.down (RowMetric.slice p ⟨0,h⟩ i) else 0

def prices (p : RealTree.Price m n) (L : ℝ) : RadiusGeom.Prices n (Active p L) :=
  Fin.cases (motive := fun t => Active p L → MetricGeom.Price t.val)
    (fun i => root p i.val) (fun t i => RowMetric.slice p t i.val)

theorem prices_zero (i : Active p L) : prices p L 0 i = root p i.val := by
  rfl

theorem prices_succ (t : Fin n) (i : Active p L) :
    prices p L t.succ i = RowMetric.slice p t i.val := by
  rfl

theorem prices_children (t : Fin n) (i : Active p L) :
    prices p L t.succ i = MetricGeom.ofChildren (fun w c => p ((⟨t,w⟩,c),i.val)) :=
  prices_succ t i

/-- No edges are required to build the price table. Only active rows
need an upper bound at each of the original n layers. -/
def Bounded (p : RealTree.Price m n) (L : ℝ) :=
  ∀ (i : Active p L) (t : Fin n), RealTree.row p i.val t.val ≤ L

theorem bounded (u : RealTree.UnitGroup v p L) : Bounded p L :=
  fun i t => u.2.1 i.val t.val

theorem mass_le (hp : Bounded p L) (t : Fin (n+1)) (i : Active p L) :
    MetricGeom.mass (prices p L t i) ≤ L := by
  induction t using Fin.cases with
  | zero =>
    obtain ⟨k,_⟩ := (Finset.mem_filter.mp i.property).2
    have hn := Nat.zero_lt_of_lt k.isLt
    rw [prices_zero, root, dite_eq_left hn]
    apply le_trans (MetricGeom.mass_push _ (MetricGeom.ancestor (Nat.le_succ 0)))
    rw [RowMetric.slice_mass]
    exact hp i _
  | succ t =>
    rw [prices_succ, RowMetric.slice_mass]
    exact hp i t

def steps (p : RealTree.Price m n) (L : ℝ) := RadiusGeom.delta (prices p L)

theorem first_free (hn : 0 < n) (i : Active p L) :
    steps p L ⟨0,hn⟩ i = 0 := by
  let t : Fin n := ⟨0,hn⟩
  change MetricGeom.gap (prices p L 0 i) (MetricGeom.down (prices p L t.succ i)) = 0
  rw [prices_zero, prices_succ, root, dite_eq_left hn]
  exact MetricGeom.gap_self _

/-- Original step t, from layer t+1 to t+2, is the full-time step t+1.
The projection and debit identity come directly from RowMetric. -/
theorem step_debit (t : Fin n) (ht : t.val + 1 < n) (i : Active p L) :
    steps p L (RowMetric.succ t ht) i = RealTree.debit p i.val t.val := by
  change MetricGeom.gap (prices p L t.succ i)
    (MetricGeom.down (prices p L (RowMetric.succ t ht).succ i)) = _
  rw [prices_succ, prices_succ]
  exact RowMetric.debit_next p t ht i.val

theorem row_sum (i : Active p L) :
    (∑ t, steps p L t i) = ∑ t ∈ Finset.range (n-1), RealTree.debit p i.val t := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_succ, show steps p L 0 i = 0 from first_free (Nat.succ_pos _) i, zero_add, Nat.succ_sub_one,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => step_debit t.castSucc (Nat.succ_lt_succ t.isLt) i

theorem motion_eq (p : RealTree.Price m n) (L : ℝ) :
    RadiusGeom.total (steps p L) = RealTree.motion p L := by
  unfold RadiusGeom.total RealTree.motion
  rw [Finset.sum_comm]
  simp_rw [row_sum]
  exact Finset.sum_coe_sort (RealTree.active p L)
    (fun i => ∑ t ∈ Finset.range (n-1), RealTree.debit p i t)

theorem budget_eq (p : RealTree.Price m n) (L B : ℝ) :
    RadiusGeom.budget B (steps p L) = RealTree.budget p L B := by
  unfold RadiusGeom.budget RealTree.budget
  rw [motion_eq, Fintype.card_coe, add_comm]

theorem budget_bound (p : RealTree.Price m n) (L B : ℝ) (hb : 0 < B) (hl : B ≤ L) :
    0 ≤ RadiusGeom.budget B (steps p L) ∧ RadiusGeom.budget B (steps p L) ≤ 2 * RealTree.M p := by
  rw [budget_eq]
  exact RealTree.budget_bound p L B hb hl

#print axioms prices_children
#print axioms mass_le
#print axioms first_free
#print axioms step_debit
#print axioms motion_eq
#print axioms budget_eq
#print axioms budget_bound


def distance (hp : Bounded p L) : RadiusGeom.Distance n (Active p L) :=
  RadiusGeom.projected (RadiusGeom.liftPrices (prices p L) (mass_le hp))

theorem distance_at (hp : Bounded p L) (t u : Fin (n+1)) (tu : t ≤ u) (i j : Active p L) :
    distance hp t u i j = MetricGeom.rho L (prices p L t i)
      (MetricGeom.project (show t.val ≤ u.val from tu) (prices p L u j)) :=
  RadiusGeom.projected_at _ _ t u tu i j

theorem distance_layer (hp : Bounded p L) (t : Fin n) (i j : Active p L) :
    distance hp t.succ t.succ i j =
      MetricGeom.rho L (RowMetric.slice p t i.val) (RowMetric.slice p t j.val) := by
  rw [distance_at hp _ _ le_rfl, MetricGeom.project_self, prices_succ, prices_succ]

theorem motion (hp : Bounded p L) (hl : 0 < L) (hb : 0 ≤ B) :
    RadiusGeom.Motion B (steps p L) (distance hp) :=
  RadiusGeom.rawMotion (prices p L) (mass_le hp) hl hb

/-- Bounds expressed entirely in the RealTree accounting convention.
The trace uses exactly the same lengths and tests as these bounds. -/
structure Output (hp : Bounded p L) (B : ℝ) (X : Fin n → Active p L → ℝ)
    (H : List (RadiusGeom.Test n (Active p L))) : Prop where
  run : RadiusGeom.Run B (steps p L) (distance hp) 1 0 X H
  dominates : ∀ t i, 3 * steps p L t i ≤ X t i
  six : RadiusGeom.budget B X ≤ 6 * RealTree.budget p L B
  tails : RadiusGeom.withTails B X ≤ 8 * RealTree.budget p L B
  each : ∀ k ∈ H, RadiusGeom.withTails B k.X ≤ 8 * RealTree.budget p L B ∧
    RadiusGeom.variation k.R ≤ 16 * RealTree.budget p L B ∧
    ∃ prior S, RadiusGeom.Run B (steps p L) (distance hp) (k.T / 2) S k.X (k :: prior) ∧
      RadiusGeom.withTails B (RadiusGeom.adjusted k.X (RadiusGeom.weighted (k :: prior)) k.R)
        ≤ 32 * RealTree.budget p L B

/-- This construction also covers an empty active set and n = 0. -/
theorem construct (hp : Bounded p L) (hl : 0 < L) (hb : 0 ≤ B) :
    ∃ X H, Output hp B X H := by
  obtain ⟨X,H,run,dom,six,tails,each⟩ :=
    RadiusGeom.constructPrices (prices p L) (mass_le hp) hl hb
  have ident := budget_eq p L B
  unfold steps at ident
  rw [ident] at six tails
  simp only [ident] at each
  exact ⟨X,H,run,dom,six,tails,each⟩

theorem output_of_run (hp : Bounded p L) (hl : 0 < L) (hb : 0 ≤ B)
    {X H} (run : RadiusGeom.Run B (steps p L) (distance hp) 1 0 X H) :
    Output hp B X H := by
  have mot := motion hp hl hb
  have ctrl := (run.state mot).control
  refine ⟨run,ctrl.dominates,?_,?_,?_⟩
  · rw [← budget_eq]; exact ctrl.six
  · rw [← budget_eq]; exact ctrl.tails
  · rw [← budget_eq]; exact run.each mot

def table (hp : Bounded p L) (B b : ℝ) (f : ℕ → RadiusGeom.Test n (Active p L))
    (a : ℕ) (visits : List (GridGeom.Visit n (Active p L))) : GridGeom.Table n (Active p L) :=
  ⟨f,a,distance hp,steps p L,b,B,visits⟩

theorem table_budget (hp : Bounded p L) (B b : ℝ) (f : ℕ → RadiusGeom.Test n (Active p L))
    (a : ℕ) (visits : List (GridGeom.Visit n (Active p L))) :
    (table hp B b f a visits).W = RealTree.budget p L B :=
  budget_eq p L B

/-- The same chronological f is used for all prefixes and all visit lists. -/
structure Execution (hp : Bounded p L) (B b : ℝ) (j : ℕ)
    (f : ℕ → RadiusGeom.Test n (Active p L)) : Prop where
  full : ∃ X, Output hp B X ((List.range (j+1)).map f).reverse
  grid : ∀ a ≤ j, ∀ vs, (table hp B b f a vs).Executed

theorem grid (hp : Bounded p L) (hl : 0 < L) (hb : 0 ≤ B) (base : 0 < b)
    (active : (RealTree.active p L).Nonempty) :
    ∃ j f, Execution hp B b j f := by
  obtain ⟨i,hi⟩ := active
  let inst : Nonempty (Active p L) := ⟨⟨i,hi⟩⟩
  obtain ⟨j,f,⟨X,run⟩,exe⟩ :=
    RadiusGeom.Bridge.gridOfPrices (prices p L) (mass_le hp) hl hb base
  exact ⟨j,f,⟨X,output_of_run hp hl hb run⟩,exe⟩

theorem active_of_good (u : RealTree.UnitGroup v p L) {t : Fin n}
    (g : RealTree.Good v p L t) : (RealTree.active p L).Nonempty :=
  ⟨(v t).i,(RealTree.incident u g).1⟩

theorem grid_of_good (u : RealTree.UnitGroup v p L) {t : Fin n}
    (g : RealTree.Good v p L t) (hb : 0 < B) (hB : B ≤ L) (base : 0 < b) :
    RealTree.budget p L B ≤ 2 * RealTree.M p ∧
    ∃ j f, Execution (bounded u) B b j f :=
  ⟨(RealTree.budget_bound p L B hb hB).2,
    grid (bounded u) u.1 hb.le base (active_of_good u g)⟩

/-- Empty groups require no grid. -/
theorem empty_or_grid (u : RealTree.UnitGroup v p L) (hb : 0 < B) (hB : B ≤ L)
    (base : 0 < b) :
    (∑ t, RealTree.clean v p L t) = 0 ∨
      (RealTree.budget p L B ≤ 2 * RealTree.M p ∧ ∃ j f, Execution (bounded u) B b j f) := by
  by_cases ex : ∃ t, RealTree.Good v p L t
  · obtain ⟨t, g⟩ := ex
    exact Or.inr (grid_of_good u g hb hB base)
  · exact Or.inl (Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => ex ⟨t,h⟩))

#print axioms distance_layer
#print axioms motion
#print axioms construct
#print axioms grid
#print axioms grid_of_good
#print axioms empty_or_grid


section Prefix
open GridGeom
variable {hp : Bounded p L} {j : ℕ} {f : ℕ → RadiusGeom.Test n (Active p L)}

/-- The radius immediately after chronological test a. The last output is zero. -/
def afterRadius (j : ℕ) (f : ℕ → RadiusGeom.Test n (Active p L)) (a : ℕ) :=
  if a < j then (f (a+1)).R else 0

theorem Execution.prefix_run (e : Execution hp B b j f) (a : ℕ) (ha : a ≤ j) :
    ∃ X u, RadiusGeom.Run B (steps p L) (distance hp) u (afterRadius j f a) X
      ((table hp B b f a []).chain (a+1)) := by
  unfold afterRadius
  by_cases h : a < j
  · rw [ite_eq_left h]
    obtain ⟨X,run⟩ := (e.grid j le_rfl []).prior_run (a+1) h
    exact ⟨X,(f (a+1)).T,run⟩
  · rw [ite_eq_right h]
    have he : a = j := by omega
    subst a
    obtain ⟨X,out⟩ := e.full
    exact ⟨X,1,out.run⟩

/-- All real prefix tables have the 32 W length bound without requiring
any visits or a hypothesis of coverage. -/
theorem Execution.grid_length (e : Execution hp B b j f) (a : ℕ) (ha : a ≤ j) :
    RadiusGeom.withTails B (table hp B b f a []).gridLength ≤ 32 * RealTree.budget p L B := by
  have h := (e.grid a ha []).history (by simp [table])
  have bound := h.bound
  rw [table_budget] at bound
  exact bound

/-- Grid visits and certificates from crossings of actual consecutive radii.
The caller supplies only the list of marks and the endpoint inequalities. -/
theorem Execution.provision (e : Execution hp B b j f) (a : ℕ) (ha : a ≤ j)
    (ms : List (Table.Mark n (Active p L)))
    (cross : ∀ w ∈ ms, (table hp B b f a []).Crossing (afterRadius j f a) w) :
    ∃ visits, let q := table hp B b f a visits
      q.History ∧ q.W = RealTree.budget p L B ∧ (∀ w ∈ ms, q.represented w) ∧
      Grid.Input q.data.ledger q.data.layout q.data.events q.data.atoms (q.data.g : ℝ) ∧
      Cross.tot q.data.atoms q.data.ledger.budget ≤ 32 * RealTree.budget p L B * (128 * (q.data.g : ℝ)) ∧
      Cross.tot q.data.events q.data.ledger.b ≤ 2^127 * (q.data.g : ℝ)^3 * RealTree.budget p L B := by
  obtain ⟨X,u,run⟩ := e.prefix_run a ha
  have exec := e.grid a ha []
  obtain ⟨vs,h,repr,paid,vol,bill⟩ := Table.provision (table hp B b f a [])
    exec.base exec.motion run ms cross
  rw [table_budget] at vol bill
  exact ⟨vs,h,table_budget _ _ _ _ _ _,repr,paid,vol,bill⟩

#print axioms Execution.prefix_run
#print axioms Execution.grid_length
#print axioms Execution.provision
end Prefix


section Observations
open EdgePrefix.RealTree

/-- The same physical active rows and terminal points as the marks in Observe. -/
def endpoint (u : UnitGroup v p L) (e : Ends v p L) : Active p L :=
  ⟨rowAt e,endpoint_active u e⟩

theorem point_eq (u : UnitGroup v p L) (i : Active p L) (t : Fin n) :
    RadiusGeom.liftPrices (prices p L) (mass_le (bounded u)) t.succ i =
      RowMetric.point p u.2.1 i.val t := by
  rfl

theorem ball_eq (u : UnitGroup v p L) (e : Ends v p L) :
    RadiusGeom.liftPrices (prices p L) (mass_le (bounded u)) e.1.val.succ (endpoint u e) =
      ballAt u e := point_eq u _ _

theorem endpoint_dist (u : UnitGroup v p L) (t : Slice v p L) :
    distance (bounded u) t.val.succ t.val.succ (endpoint u (t,true)) (endpoint u (t,false)) =
      MetricGeom.D (t.val.val+1) (ballAt u (t,true)) (ballAt u (t,false)) := by
  rfl

/-- Discharge the 192 b proximity premise for either order of a real pair. -/
theorem nearby (u : UnitGroup v p L) (t : Slice v p L) (side : Bool) :
    distance (bounded u) t.val.succ t.val.succ
      (endpoint u (t,side)) (endpoint u (t,!side)) ≤ 192 * scaleAt u t := by
  have near : distance (bounded u) t.val.succ t.val.succ
      (endpoint u (t,true)) (endpoint u (t,false)) ≤ 192 * scaleAt u t := by
    rw [endpoint_dist]
    have d := MetricGeom.D_upper u.1 (t.val.val+1) (ballAt u (t,true)) (ballAt u (t,false))
    have cost := (RealTree.gain u t).2.1
    linarith only [d,cost]
  cases side with
  | true => exact near
  | false =>
    rw [(motion (bounded u) u.1 (le_refl (0 : ℝ))).symm]
    exact near

/-- Choose the top and bottom from actual observed scales, encoding
every scale by a nonnegative exponent relative to the bottom. -/
structure Scales (u : UnitGroup v p L) (B b : ℝ) (idx : Slice v p L → ℕ) : Prop where
  pos : 0 < b
  top : 0 < B
  cap : B ≤ L
  hasBase : ∃ t, scaleAt u t = b
  hasTop : ∃ t, scaleAt u t = B
  upper : ∀ t, scaleAt u t ≤ B
  dyadic : ∀ t, GridGeom.dy b (idx t) = scaleAt u t

theorem scales (u : UnitGroup v p L) (ne : Nonempty (Slice v p L)) :
    ∃ B b idx, Scales u B b idx := by
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ (expAt u) Finset.univ_nonempty
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ (scaleAt u) Finset.univ_nonempty
  have ps := (size_bounds u (s,true)).1
  have pt := size_bounds u (t,true)
  refine ⟨scaleAt u t, scaleAt u s, fun r => expAt u s - expAt u r,
    ps,pt.1,pt.2,⟨s,rfl⟩,⟨t,rfl⟩,fun r => ht r (Finset.mem_univ _),?_⟩
  intro r
  have eq := Nat.sub_add_cancel (hs r (Finset.mem_univ _))
  unfold GridGeom.dy scaleAt
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), mul_assoc,
    ← pow_add, eq]

theorem observed (u : UnitGroup v p L) :
    (∑ t, clean v p L t) = 0 ∨
    ∃ B b idx j f, Scales u B b idx ∧
      (0 ≤ RealTree.budget p L B ∧ RealTree.budget p L B ≤ 2 * M p) ∧
      Execution (bounded u) B b j f := by
  by_cases ex : Nonempty (Slice v p L)
  · obtain ⟨B,b,idx,hs⟩ := scales u ex
    obtain ⟨t⟩ := ex
    obtain ⟨j,f,h⟩ := grid (bounded u) u.1 hs.top.le hs.pos (active_of_good u t.property)
    exact Or.inr ⟨B,b,idx,j,f,hs,RealTree.budget_bound p L B hs.top hs.cap,h⟩
  · exact Or.inl (Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => ex ⟨⟨t,h⟩⟩))

#print axioms ball_eq
#print axioms nearby
#print axioms scales
#print axioms observed
end Observations


section FirstCrossing
open GridGeom
variable {hp : Bounded p L} {j : ℕ} {f : ℕ → RadiusGeom.Test n (Active p L)}

theorem threshold_pos {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 < Data.threshold k s := by
  have hg : (1 : ℝ) < G k := by exact_mod_cast (show 1 < G k by unfold G; omega)
  exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < G k)).mpr hg))

private theorem initial_radius {T : ℕ} {R X}
    (r : RadiusGeom.Run B (steps p L) (distance hp) T R X []) :
    R = fun _ _ => 4*B := by cases r; rfl

/-- The first strict crossing gives genuinely new witnesses on distinct
rows for the entire prefix, even when the crossing occurs in the final round. -/
theorem Execution.firstCrossing (e : Execution hp B b j f) (t : Fin (n+1))
    (i : Active p L) {s : ℝ} (hs : 0 < s) (top : s ≤ B) :
    ∃ a ≤ j, (∀ r < a, Data.threshold ((f r).T / 2) s ≤ afterRadius j f r t i) ∧
      Data.threshold (f a).T s ≤ (f a).R t i ∧
      afterRadius j f a t i < Data.threshold ((f a).T / 2) s ∧
      Check.Enough ((f a).T / 2)
        (RadiusGeom.accepted (distance hp) ((List.range (a+1)).map f).reverse t i
          (Data.threshold ((f a).T / 2) s)) := by
  let hit (a : ℕ) := afterRadius j f a t i < Data.threshold ((f a).T / 2) s
  have last : hit j := by
    unfold hit afterRadius
    rw [ite_eq_right (lt_irrefl _)]
    exact threshold_pos hs _
  have ex : ∃ a, hit a := ⟨j,last⟩
  let a := Nat.find ex
  have ha : a ≤ j := Nat.find_min' ex last
  have first : hit a := Nat.find_spec ex
  have before (r : ℕ) (hr : r < a) :
      Data.threshold ((f r).T / 2) s ≤ afterRadius j f r t i :=
    le_of_not_gt (Nat.find_min ex hr)
  have prev (k : ℕ) (hk : k ≤ j) : Data.threshold (f k).T s ≤ (f k).R t i ∨ a < k := by
    by_cases h : a < k
    · exact Or.inr h
    left
    cases k with
    | zero =>
      obtain ⟨X,r⟩ := (e.grid j le_rfl []).prior_run 0 (Nat.zero_le _)
      have eq : (f 0).R = fun _ _ => 4*B := initial_radius (hp := hp) r
      rw [eq]
      linarith only [Data.threshold_le hs (f 0).T,top,hs]
    | succ r =>
      have old := before r (by omega)
      rw [afterRadius, ite_eq_left (show r < j by omega)] at old
      have rank : (f (r+1)).T = (f r).T / 2 :=
        ((e.grid j le_rfl []).round _ hk).2.1
      rw [rank]
      exact old
  have prior := (prev a ha).resolve_right (lt_irrefl _)
  refine ⟨a,ha,before,prior,first,?_⟩
  obtain ⟨X,u,run⟩ := e.prefix_run a ha
  rw [Table.chain_succ] at run
  have exec := e.grid a ha []
  obtain ⟨eq,_,ht,cut,_⟩ := run.peel exec.motion
  rw [eq] at cut
  change 2 ≤ (f a).T at ht
  have gap := Data.gap (t := (f a).T) ht hs
  have lo : Data.threshold ((f a).T / 2) s < (f a).R t i := by
    linarith only [prior,gap,mesh_pos ht hs]
  have cap : Data.threshold ((f a).T / 2) s < 4 * B := by
    linarith only [top,hs,Data.threshold_le hs ((f a).T / 2)]
  have cert := (cut t i _).mp (show afterRadius j f a t i ≤ Data.threshold ((f a).T / 2) s from
    le_of_lt first)
  rw [← Table.chain_succ] at cert
  exact Check.rawWitnesses lo cap cert

#print axioms Execution.firstCrossing
end FirstCrossing

end RunInput
