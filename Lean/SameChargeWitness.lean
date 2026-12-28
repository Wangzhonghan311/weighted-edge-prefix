import SameChargePack
import VisitSplitGrid
noncomputable section
namespace SameCharge
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom VisitSplit Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

abbrev Z (u : UnitGroup v p L) := RadiusGeom.liftPrices (prices p L) (mass_le (bounded u))

theorem ntri {n : ℕ} {L : ℝ} (t : ℕ) (x y z : MetricGeom.Ball n L) :
    MetricGeom.N t x z ≤ MetricGeom.N t x y + MetricGeom.N t y z :=
  MetricGeom.gap_tri _ _ _

theorem threshold {b : ℝ} (hb : 0 < b) (k : ℕ) : Data.threshold k b ≤ b/2^112 := by
  unfold Data.threshold
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

variable (r : Plan u) (e : Ends v p L) (i : ℕ)
def rank := (r.tests i).T
def num := rank r i / 2

theorem rank_ge (hi : i ≤ r.last) : 2 ≤ rank r i :=
  ((r.run.grid r.last le_rfl []).round i hi).1

theorem num_pos (hi : i ≤ r.last) : 0 < num r i := by
  have := rank_ge r i hi
  unfold num
  omega

def group := (rows_of_enough (r.first_spec e).2.2.2.2).choose
def whenAt := (rows_of_enough (r.first_spec e).2.2.2.2).choose_spec.choose

theorem group_card (he : r.first e = i) : (group r e).card = num r i := by
  subst i
  exact (rows_of_enough (r.first_spec e).2.2.2.2).choose_spec.choose_spec.1

variable {i e} {l : Active p L}
theorem passed (he : r.first e = i) (hl : l ∈ group r e) :
    birth e ≤ whenAt r e l ∧
    Check.Pass (D (rank r i)) (K (rank r i)) ((r.tests i).R (birth e) (endpoint u e))
      ((r.tests i).R (whenAt r e l) l) (distance (bounded u) (birth e) (whenAt r e l) (endpoint u e) l)
      (RadiusGeom.span (r.tests i).X (birth e) (whenAt r e l) l)
      (Data.threshold (num r i) (sizeAt u e)) := by
  subst i
  have ok := (rows_of_enough (r.first_spec e).2.2.2.2).choose_spec.choose_spec.2 l hl
  refine ⟨ok.1,ok.2.2.2 (r.tests (r.first e)) ?_⟩
  exact List.mem_reverse.mpr (List.mem_map.mpr
    ⟨r.first e,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩)

theorem near (hl : l ∈ group r e) :
    MetricGeom.N (timeAt e) (ballAt u e) (Z u (whenAt r e l) l) ≤ 5*(sizeAt u e / 2^112) := by
  have q := (passed r rfl hl).2.distance.trans (threshold (size_bounds u e).1 _)
  rw [← ball_eq u e]
  exact (MetricGeom.D_lower u.1 _ _ _).trans (mul_le_mul_of_nonneg_left q (by norm_num))

theorem short (he : r.first e = i) (hl : l ∈ group r e)
    (high : K (rank r i) * sizeAt u e < (r.tests i).R (birth e) (endpoint u e)) :
    RadiusGeom.span (r.tests i).X (birth e) (whenAt r e l) l ≤
    D (rank r i) * (sizeAt u e / 2^112) := by
  have h := rank_ge r i (he ▸ r.valid e)
  have k : 0 ≤ K (rank r i) := by linarith only [bigK h,bigD h]
  have lag := (passed r he hl).2.lag.resolve_right
    (fun a => high.not_ge (a.trans (mul_le_mul_of_nonneg_left
      (Data.threshold_le (size_bounds u e).1 _) k)))
  exact lag.trans (mul_le_mul_of_nonneg_left (threshold (size_bounds u e).1 _)
    (by linarith only [bigD h]))

theorem raw_history (hi : i ≤ r.last) : (r.raw i).History :=
  (r.run.grid i hi []).history (by simp [table])

theorem dom (hi : i ≤ r.last) (k : Fin n) (l : Active p L) :
    3 * steps p L k l ≤ (r.tests i).X k l := by
  have h := raw_history r hi
  exact ((h.control _ le_rfl).next (h.rank_all _) (h.step _ le_rfl)).dominates k l

theorem tails (hi : i ≤ r.last) :
    RadiusGeom.withTails r.B (r.tests i).X ≤ 8 * RealTree.budget p L r.B := by
  have h := raw_history r hi
  rw [← RunInput.budget_eq]
  exact ((h.control _ le_rfl).next (h.rank_all _) (h.step _ le_rfl)).tails

def clock (r : Plan u) (i : ℕ) (l : Active p L) := Linear.atTime ((r.raw i).L l)

theorem move (hi : i ≤ r.last) (l : Active p L) {a b : Fin (n+1)} (ab : a ≤ b) :
    MetricGeom.D a.val (Z u a l) (Z u b l) ≤ clock r i l b - clock r i l a := by
  have g := RadiusGeom.projected_path (Z u) u.1 a b ab l
  unfold Z at g
  rw [RadiusGeom.delta_eq] at g
  have bd (k : Fin n) (j : Active p L) : 3 * steps p L k j ≤ (r.raw i).gridLength k j :=
    (dom r hi k j).trans (AltGrid.lengths (raw_history r hi) (le_refl _) j k).2
  have aux := RadiusGeom.span_mono bd a b l
  rw [span_eq (r.raw i).gridLength ab] at aux
  exact g.trans aux

theorem move_abs (hi : i ≤ r.last) (l : Active p L) {a b : Fin (n+1)} {t : ℕ}
    (ta : t ≤ a.val) (tb : t ≤ b.val) :
    MetricGeom.N t (Z u a l) (Z u b l) ≤ 5 * |clock r i l b - clock r i l a| := by
  rcases le_total a b with h | h
  · exact (MetricGeom.N_mono ta _ _).trans ((MetricGeom.D_lower u.1 _ _ _).trans
      (mul_le_mul_of_nonneg_left ((move r hi l h).trans (le_abs_self _)) (by norm_num)))
  · rw [Marks.N_symm,abs_sub_comm]
    exact (MetricGeom.N_mono tb _ _).trans ((MetricGeom.D_lower u.1 _ _ _).trans
      (mul_le_mul_of_nonneg_left ((move r hi l h).trans (le_abs_self _)) (by norm_num)))

#print axioms passed
#print axioms near
#print axioms short
#print axioms move_abs
end SameCharge
