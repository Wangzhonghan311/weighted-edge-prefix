import MetricGeom
import Imbalance

/-! The time t : Fin n of RealTree has t.val previous bits and one current
bit. Its signed row slice lives at depth t.val + 1. The newest bit is first. -/
noncomputable section
namespace RowMetric
open EdgePrefix MetricGeom
variable {m n : ℕ} {L scale : ℝ}
variable (v : Fin n → Edge m) (p : RealTree.Price m n) (t : Fin n)

/-- Coordinates in a single RealTree layer, indexed as a full bit string. -/
def key (t : Fin n) (w : Hist (t.val+1)) : RealTree.Child n :=
  (⟨t, Fin.tail w⟩, w 0)

def slice (p : RealTree.Price m n) (t : Fin n) (i : Fin m) : Price (t.val+1) :=
  ofChildren fun w b => p ((⟨t,w⟩,b),i)

theorem slice_apply (i : Fin m) (w : Hist (t.val+1)) :
    slice p t i w = p (key t w,i) := rfl

theorem slice_child (i : Fin m) (w : Hist t.val) (b : Bool) :
    slice p t i (child w b) = p ((⟨t,w⟩,b),i) :=
  ofChildren_apply _ _ _

theorem slice_down (i : Fin m) (w : Hist t.val) :
    down (slice p t i) w = RealTree.both p ⟨t,w⟩ i :=
  down_ofChildren _ _

theorem slice_mass (i : Fin m) : mass (slice p t i) = RealTree.row p i t.val := by
  rw [mass, sum_children, RealTree.layerExpression]
  simp only [slice_child]

theorem slice_loss (i : Fin m) :
    mass (slice p t i) - mass (down (slice p t i)) = RealTree.shrink p i t := by
  rw [mass, sum_children, mass, ← Finset.sum_sub_distrib]
  simp only [slice_child, slice_down, RealTree.shrink, RealTree.layer, RealTree.dropAt]

def q : Price (t.val+1) :=
  charge (v t).a (v t).c (slice p t (v t).i) (slice p t (v t).j)

theorem charge_eq :
    q v p t = ofChildren (fun w b => RealTree.q v p ⟨t,w⟩ b) := rfl

theorem jump_eq_d : jump (q v p t) = RealTree.d v p t := by
  rw [charge_eq, jump_ofChildren]
  rfl

theorem down_eq_D : mass (down (q v p t)) = RealTree.D v p t := by
  rw [charge_eq]
  simp only [mass, down_ofChildren, RealTree.D, RealTree.layer, RealTree.meanSum]

theorem weighted_eq :
    (v t).a * (mass (slice p t (v t).i) - mass (down (slice p t (v t).i))) +
    (v t).c * (mass (slice p t (v t).j) - mass (down (slice p t (v t).j))) =
    RealTree.weighted v p t := by
  rw [slice_loss, slice_loss]
  rfl

/-- Exact correspondence on an already recoded edge and price array.
The upper and sign bounds come from the edge itself. -/
theorem retained_iff :
    Retained L (v t).a (v t).c scale (slice p t (v t).i) (slice p t (v t).j) ↔
      0 < L ∧ RealTree.row p (v t).i t.val = L ∧ RealTree.row p (v t).j t.val = L ∧
      1/16 ≤ (v t).a ∧ 15 * RealTree.D v p t < 8 * RealTree.d v p t ∧
      262144 * RealTree.shrink p (v t).j t ≤ L ∧
      RealTree.weighted v p t ≤ RealTree.d v p t / 15 ∧
      scale / 2 < RealTree.d v p t ∧ RealTree.d v p t ≤ scale := by
  rw [← slice_mass, ← slice_mass, ← down_eq_D, ← jump_eq_d,
      ← weighted_eq, ← slice_loss]
  constructor
  · intro h
    rw [h.left, h.right]
    exact ⟨h.pos, rfl, rfl, h.lo, h.profit, h.small, h.weighted, h.lower, h.upper⟩
  · rintro ⟨pos, l, r, lo, profit, small, weighted, lower, upper⟩
    rw [r] at small
    rw [l, r] at weighted
    exact ⟨pos, l, r, lo, (v t).ha.2, (v t).hc.1, profit, small, weighted, lower, upper⟩

theorem retained (hL : 0 < L)
    (left : RealTree.row p (v t).i t.val = L) (right : RealTree.row p (v t).j t.val = L)
    (lo : 1/16 ≤ (v t).a) (profit : 15 * RealTree.D v p t < 8 * RealTree.d v p t)
    (small : 262144 * RealTree.shrink p (v t).j t ≤ L)
    (weighted : RealTree.weighted v p t ≤ RealTree.d v p t / 15)
    (lower : scale / 2 < RealTree.d v p t) (upper : RealTree.d v p t ≤ scale) :
    Retained L (v t).a (v t).c scale (slice p t (v t).i) (slice p t (v t).j) :=
  (retained_iff v p t).mpr ⟨hL, left, right, lo, profit, small, weighted, lower, upper⟩

/-- Positive kept contribution supplies both profitability and balance.
The lower band cut is L/4 since L = 8h. -/
theorem retained_of_kept (hL : 0 < L)
    (left : RealTree.row p (v t).i t.val = L) (right : RealTree.row p (v t).j t.val = L)
    (kept : 0 < RealTree.kept v p t)
    (band : L / 4 ≤ max (RealTree.A1 v p t) (RealTree.A2 v p t))
    (small : 262144 * RealTree.shrink p (v t).j t ≤ L)
    (weighted : RealTree.weighted v p t ≤ RealTree.d v p t / 15)
    (lower : scale / 2 < RealTree.d v p t) (upper : RealTree.d v p t ≤ scale) :
    Retained L (v t).a (v t).c scale (slice p t (v t).i) (slice p t (v t).j) := by
  unfold RealTree.kept at kept
  split at kept
  · exact (lt_irrefl _ kept).elim
  next bal =>
    have h := le_of_not_gt (show ¬ RealTree.unbalanced v p t from bal)
    have l : L/16 ≤ RealTree.A1 v p t := by
      linarith only [band, h, min_le_left (RealTree.A1 v p t) (RealTree.A2 v p t)]
    rw [RealTree.A1, left] at l
    have lo : 1/16 ≤ (v t).a := by
      apply le_of_mul_le_mul_right _ hL
      linarith only [l]
    unfold RealTree.profit at kept
    split at kept
    · exact retained v p t hL left right lo (by assumption) small weighted lower upper
    · exact (lt_irrefl _ kept).elim

#print axioms slice_mass
#print axioms slice_loss
#print axioms jump_eq_d
#print axioms down_eq_D
#print axioms weighted_eq
#print axioms retained_iff
#print axioms retained_of_kept

/-- Accept exactly the local disjunction supplied by UnitGroup at t.
A zero recoded edge is excluded by the strict profit test. -/
theorem retained_of_unit (hL : 0 < L)
    (unit : ((v t).a = 0 ∧ (v t).c = 0) ∨
      (1/16 ≤ (v t).a ∧ 1/16 ≤ (v t).c ∧ RealTree.row p (v t).i t.val = L ∧
        RealTree.row p (v t).j t.val = L))
    (profit : 15 * RealTree.D v p t < 8 * RealTree.d v p t)
    (small : 262144 * RealTree.shrink p (v t).j t ≤ L)
    (weighted : RealTree.weighted v p t ≤ RealTree.d v p t / 15)
    (lower : scale / 2 < RealTree.d v p t) (upper : RealTree.d v p t ≤ scale) :
    Retained L (v t).a (v t).c scale (slice p t (v t).i) (slice p t (v t).j) := by
  rcases unit with ⟨ha,hc⟩ | ⟨lo,_,l,r⟩
  · have j := RealTree.jump_le v p t
    rw [ha,hc] at j
    have nonneg := mass_nonneg (down (q v p t))
    rw [down_eq_D] at nonneg
    linarith only [j, nonneg, profit]
  · exact retained v p t hL l r lo profit small weighted lower upper

/-- Unfolded input types allow direct use of UnitGroup and Good while
keeping this module independent of the order of the parallel builds. -/
theorem retained_of_good
    (group : 0 < L ∧ (∀ i k, RealTree.row p i k ≤ L) ∧ ∀ r : Fin n,
      ((v r).a = 0 ∧ (v r).c = 0) ∨
      (1/16 ≤ (v r).a ∧ 1/16 ≤ (v r).c ∧ RealTree.row p (v r).i r.val = L ∧
        RealTree.row p (v r).j r.val = L))
    (good : 15 * RealTree.D v p t < 8 * RealTree.d v p t ∧
      262144 * RealTree.shrink p (v t).i t ≤ L ∧
      262144 * RealTree.shrink p (v t).j t ≤ L ∧
      RealTree.weighted v p t ≤ RealTree.d v p t / 15)
    (lower : scale / 2 < RealTree.d v p t) (upper : RealTree.d v p t ≤ scale) :
    Retained L (v t).a (v t).c scale (slice p t (v t).i) (slice p t (v t).j) :=
  retained_of_unit v p t group.1 (group.2.2 t) good.1 good.2.2.1 good.2.2.2 lower upper

/-! Match the list-based parent of RealTree with deletion of the newest
bit. Projecting the next time then computes the exact signed array at t. -/

abbrev succ (t : Fin n) (ht : t.val + 1 < n) : Fin n := ⟨t.val + 1, ht⟩

private theorem hist_ext (r s : RealTree.Hist n) (e : List.ofFn r.2 = List.ofFn s.2) :
    r = s := by
  rcases r with ⟨⟨a,ha⟩,u⟩
  rcases s with ⟨⟨b,hb⟩,w⟩
  change List.ofFn u = List.ofFn w at e
  have ab : a = b := by simpa using congrArg List.length e
  subst b
  have uw := List.ofFn_injective e
  subst w
  rfl

theorem parent_succ (ht : t.val + 1 < n) (w : Hist (t.val+1)) :
    RealTree.parent ⟨succ t ht,w⟩ = some (key t w) := by
  change RealTree.previous n (List.ofFn w) = _
  rw [List.ofFn_succ]
  have bound : (List.ofFn (fun i : Fin t.val => w i.succ)).length < n := by
    simp
  simp only [RealTree.previous, dite_eq_left bound, key]
  congr 2
  apply hist_ext
  change List.ofFn (List.ofFn (fun i : Fin t.val => w i.succ)).get = List.ofFn (Fin.tail w)
  rw [List.ofFn_get]
  rfl

theorem key_injective : Function.Injective (key t) := by
  intro u w e
  have sub : List.ofFn (Fin.tail u) = List.ofFn (Fin.tail w) :=
    congrArg (fun c : RealTree.Child n => List.ofFn c.1.2) e
  have first : u 0 = w 0 := congrArg Prod.snd e
  exact List.ofFn_injective (by
    rw [List.ofFn_succ, List.ofFn_succ, first]
    exact congrArg (List.cons (w 0)) sub)

theorem parent_key_iff (ht : t.val + 1 < n) (w : Hist (t.val+1)) (r : RealTree.Hist n) :
    RealTree.parent r = some (key t w) ↔ r = ⟨succ t ht, w⟩ := by
  constructor
  · intro e
    rcases r with ⟨s,u⟩
    have h : s = succ t ht := Fin.ext (RealTree.predecessor (c := (⟨s,u⟩,true)) e)
    subst s
    rw [parent_succ t ht u] at e
    have same := key_injective t (Option.some.inj e)
    subst u
    rfl
  · rintro rfl
    exact parent_succ t ht w

theorem project_apply (ht : t.val + 1 < n) (i : Fin m) (w : Hist (t.val+1)) :
    RealTree.project p (key t w,i) = RealTree.both p ⟨succ t ht,w⟩ i := by
  rw [RealTree.proj_expand, Finset.sum_eq_single (⟨succ t ht,w⟩ : RealTree.Hist n)]
  · rw [ite_eq_left (parent_succ t ht w)]
  · intro r _ ne
    exact ite_eq_right (fun h => ne ((parent_key_iff t ht w r).mp h))
  · simp

theorem project_next (ht : t.val + 1 < n) (i : Fin m) :
    slice (RealTree.project p) t i = down (slice p (succ t ht) i) := by
  funext w
  exact (project_apply p t ht i w).trans (slice_down p (succ t ht) i w).symm

theorem project_last (ht : t.val + 1 = n) (i : Fin m) :
    slice (RealTree.project p) t i = 0 := by
  funext w
  exact RealTree.last_drop p i (key t w) ht

theorem down_eq (i : Fin m) :
    mass (slice (RealTree.project p) t i) = RealTree.down p i t.val :=
  slice_mass (RealTree.project p) t i

theorem debit_eq (i : Fin m) :
    MetricGeom.gap (slice p t i) (slice (RealTree.project p) t i) = RealTree.debit p i t.val := by
  have eq : slice p t i - slice (RealTree.project p) t i = slice (p - RealTree.project p) t i :=
    rfl
  rw [MetricGeom.gap, eq]
  exact slice_mass (p - RealTree.project p) t i

theorem down_next (ht : t.val + 1 < n) (i : Fin m) :
    mass (down (slice p (succ t ht) i)) = RealTree.down p i t.val := by
  rw [← project_next, down_eq]

theorem debit_next (ht : t.val + 1 < n) (i : Fin m) :
    MetricGeom.gap (slice p t i) (down (slice p (succ t ht) i)) = RealTree.debit p i t.val := by
  rw [← project_next, debit_eq]

theorem down_last (ht : t.val + 1 = n) (i : Fin m) : RealTree.down p i t.val = 0 := by
  rw [← down_eq, project_last p t ht]
  simp [mass]

theorem debit_last (ht : t.val + 1 = n) (i : Fin m) :
    RealTree.debit p i t.val = RealTree.row p i t.val := by
  rw [← debit_eq, project_last p t ht, MetricGeom.gap, sub_zero, slice_mass]

#print axioms retained_of_unit
#print axioms parent_key_iff
#print axioms project_next
#print axioms debit_next
#print axioms debit_last

theorem rowCost_eq (i : Fin m) :
    (∑ t : Fin n, MetricGeom.gap (slice p t i) (slice (RealTree.project p) t i)) =
      RealTree.rowCost p i := by
  simp only [debit_eq, RealTree.rowCost]
  exact Fin.sum_univ_eq_sum_range (RealTree.debit p i) n

theorem M_eq :
    (∑ i, ∑ t : Fin n, MetricGeom.gap (slice p t i) (slice (RealTree.project p) t i)) =
      RealTree.M p := by
  simp_rw [rowCost_eq]
  exact RealTree.total p

section Motion
variable (bounded : ∀ i k, RealTree.row p i k ≤ L) (i : Fin m)

/-- A single terminal alphabet for all times in a bounded group. -/
def point (p : RealTree.Price m n) (bounded : ∀ i k, RealTree.row p i k ≤ L)
    (i : Fin m) (t : Fin n) : Ball n L :=
  terminal t.isLt (slice p t i) ((slice_mass p t i).le.trans (bounded i t.val))

theorem point_at :
    project (show t.val+1 ≤ n from t.isLt) (point p bounded i t).val = slice p t i :=
  project_extend t.isLt _

theorem point_mass : mass (point p bounded i t).val = RealTree.row p i t.val :=
  (mass_extend t.isLt _).trans (slice_mass p t i)

theorem point_next (ht : t.val + 1 < n) :
    project (show t.val+1 ≤ n from t.isLt) (point p bounded i (succ t ht)).val =
      slice (RealTree.project p) t i := by
  rw [project_next p t ht i]
  exact earlier_extend (Nat.le_succ (t.val+1)) (succ t ht).isLt _

theorem N_step (ht : t.val + 1 < n) :
    N (t.val+1) (point p bounded i t) (point p bounded i (succ t ht)) =
      RealTree.debit p i t.val := by
  rw [N_at t.isLt, point_at, point_next, debit_eq]

/-- Internal steps, excluding the final drop. The index type is empty
when the row has fewer than two times. -/
def stepLength (p : RealTree.Price m n) (bounded : ∀ i k, RealTree.row p i k ≤ L)
    (i : Fin m) (k : Fin (n-1)) : ℝ :=
  let s : Fin n := ⟨k.val, by omega⟩
  N (s.val+1) (point p bounded i s) (point p bounded i (succ s (by dsimp [s]; omega)))

theorem stepLength_eq (k : Fin (n-1)) :
    stepLength p bounded i k = RealTree.debit p i k.val :=
  N_step p ⟨k.val, by omega⟩ bounded i (by dsimp; omega)

theorem sum_steps :
    (∑ k, stepLength p bounded i k) = ∑ k ∈ Finset.range (n-1), RealTree.debit p i k := by
  simp only [stepLength_eq]
  exact Fin.sum_univ_eq_sum_range (RealTree.debit p i) (n-1)

theorem N_between (s : Fin n) (ts : t ≤ s) {r : ℕ} (hr : r ≤ t.val+1) :
    N r (point p bounded i t) (point p bounded i s) ≤
      ∑ k ∈ Finset.Ico t.val s.val, RealTree.debit p i k := by
  suffices aux : ∀ (k : ℕ) (hk : k < n), t.val ≤ k →
      N r (point p bounded i t) (point p bounded i ⟨k,hk⟩) ≤
        ∑ j ∈ Finset.Ico t.val k, RealTree.debit p i j from aux _ s.isLt ts
  intro k hk tk
  induction tk with
  | refl =>
    rw [Finset.Ico_self, Finset.sum_empty]
    exact (gap_self (observe r (point p bounded i t))).le
  | @step k tk ih =>
    have hk' : k < n := by omega
    let w : Fin n := ⟨k, hk'⟩
    have step : N r (point p bounded i w) (point p bounded i (succ w hk)) ≤
        RealTree.debit p i k :=
      (N_mono (show r ≤ w.val+1 from hr.trans (Nat.succ_le_succ tk)) _ _).trans
        (N_step p w bounded i hk).le
    rw [Finset.sum_Ico_succ_top tk]
    exact (gap_tri _ (observe r (point p bounded i w)) _).trans
      (add_le_add (ih hk') step)

theorem D_between (s : Fin n) (ts : t ≤ s) {r : ℕ} (hr : r ≤ t.val+1) (hL : 0 < L) :
    D r (point p bounded i t) (point p bounded i s) ≤
      3 * ∑ k ∈ Finset.Ico t.val s.val, RealTree.debit p i k :=
  (D_upper hL _ _ _).trans
    (mul_le_mul_of_nonneg_left (N_between p t bounded i s ts hr) (by norm_num))

theorem endpoints
    (h : Retained L (v t).a (v t).c scale (slice p t (v t).i) (slice p t (v t).j)) :
    let U := point p bounded (v t).i t
    let V := point p bounded (v t).j t
    2 * scale < 5 * N (t.val+1) U V ∧ N (t.val+1) U V ≤ 64 * scale ∧
    scale ≤ 26624 * (D (t.val+1) U V - D t.val U V) :=
  h.endpoints t.isLt _ _ (point_at p t bounded _) (point_at p t bounded _)

end Motion

#print axioms retained_of_good
#print axioms M_eq
#print axioms N_step
#print axioms sum_steps
#print axioms N_between
#print axioms D_between
#print axioms endpoints
end RowMetric
end

