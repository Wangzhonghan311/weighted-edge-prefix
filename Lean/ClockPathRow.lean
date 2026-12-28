import ClockPath

/-! Real rows, assigned lengths and the shortening tail. The uncharged
root step is omitted from the path. All remaining discrete prices,
including those at unobserved depths, come from the RunInput table. -/
noncomputable section
namespace ClockPath
open ShiftGeom ShiftGeom.Steps MetricGeom EdgePrefix RunInput
variable {m n : ℕ} {L B : ℝ} {p : RealTree.Price m n}

def factor (B s : ℝ) := if s ≤ B then 0 else (s-B)/s

theorem factor_spec (hb : 0 ≤ B) {s : ℝ} (_hs : 0 ≤ s) :
    0 ≤ factor B s ∧ factor B s ≤ 1 ∧ factor B s * s = s - min B s := by
  unfold factor
  split
  next h => simp [min_eq_right h]
  next h =>
    have l := lt_of_not_ge h
    have pos := hb.trans_lt l
    rw [min_eq_left l.le, div_mul_cancel₀ _ pos.ne']
    exact ⟨div_nonneg (sub_nonneg.mpr l.le) pos.le, (div_le_one pos).mpr (by linarith), rfl⟩

def trim (hb : 0 ≤ B) (a : Ball n L) : Ball n L :=
  ⟨fun j => factor B (mass a.val) * a.val j, by
    obtain ⟨lo,_,eq⟩ := factor_spec hb (mass_nonneg a.val)
    rw [mass_scale, abs_of_nonneg lo, eq]
    exact (sub_le_self _ (le_min hb (mass_nonneg _))).trans a.property⟩

theorem trim_spec (hb : 0 ≤ B) (cap : B ≤ L) (a : Ball n L) :
    mass (trim hb a).val ≤ L-B ∧ N n a (trim hb a) = min B (mass a.val) := by
  obtain ⟨lo,hi,eq⟩ := factor_spec hb (mass_nonneg a.val)
  constructor
  · unfold trim
    simp only [mass_scale, abs_of_nonneg lo, eq]
    rcases le_total B (mass a.val) with h | h
    · rw [min_eq_left h]; exact sub_le_sub a.property le_rfl
    · rw [min_eq_right h, sub_self]; exact sub_nonneg.mpr cap
  · rw [N_at le_rfl, project_self, project_self, MetricGeom.gap]
    have Id : a.val - (trim hb a).val =
        fun j => (1-factor B (mass a.val)) * a.val j := by
      funext j
      simp only [Pi.sub_apply, trim]
      ring
    rw [Id, mass_scale, abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith only [eq]

/-- An assignment need only dominate motion, with no lower bound on
the number or the lengths of its positive steps. -/
structure Allocation (p : RealTree.Price m n) (L B : ℝ)
    (X : Fin n → Active p L → ℝ) : Prop where
  bounded : Bounded p L
  pos : 0 < L
  base : 0 ≤ B
  cap : B ≤ L
  dominates : ∀ t i, steps p L t i ≤ X t i

namespace Allocation
variable {X : Fin n → Active p L → ℝ} (a : Allocation p L B X) (r : Active p L)

theorem of_three (hp : Bounded p L) (hl : 0 < L) (hb : 0 ≤ B) (cap : B ≤ L)
    (dom : ∀ t i, 3 * steps p L t i ≤ X t i) : Allocation p L B X :=
  ⟨hp, hl, hb, cap, fun t i => by
    have h : 0 ≤ steps p L t i := gap_nonneg _ _
    linarith only [dom t i,h]⟩

include a in
theorem nonneg (t : Fin n) : 0 ≤ X t r :=
  (show 0 ≤ steps p L t r from gap_nonneg _ _).trans (a.dominates t r)

def full (t : Fin (n+1)) : Ball n L :=
  RadiusGeom.liftPrices (prices p L) (mass_le a.bounded) t r

def node (i : ℕ) : Ball n L :=
  if h : i < n then a.full r (Fin.succ ⟨i,h⟩)
  else trim a.base (a.full r (Fin.last n))

def schedule : Steps where
  n := n
  len i := if h : i+1 < n then X ⟨i+1,h⟩ r else 3*B
  nonneg i _ := by
    split
    · exact a.nonneg r _
    · exact mul_nonneg (by norm_num) a.base

theorem node_at (t : Fin n) : a.node r t.val = a.full r t.succ := by
  rw [node, dite_eq_left t.isLt]

theorem node_last : a.node r n = trim a.base (a.full r (Fin.last n)) := by
  rw [node, dite_eq_right (lt_irrefl n)]

theorem pay (i : ℕ) (hi : i < (a.schedule r).n) :
    N (i+1) (a.node r i) (a.node r (i+1)) ≤ (a.schedule r).len i := by
  change i < n at hi
  have e := a.node_at r ⟨i,hi⟩
  simp only at e
  rw [e]
  by_cases hn : i+1 < n
  · rw [node, dite_eq_left hn]
    let t : Fin n := ⟨i+1,hn⟩
    have d := a.dominates t r
    unfold steps at d
    rw [← RadiusGeom.delta_eq (prices p L) (mass_le a.bounded)] at d
    simpa only [schedule, dite_eq_left hn] using
      (show N (i+1) (a.full r (Fin.succ ⟨i,hi⟩)) (a.full r t.succ) ≤ X t r from d)
  · have eq : i+1 = n := by omega
    have last : (Fin.succ ⟨i,hi⟩ : Fin (n+1)) = Fin.last n := Fin.ext eq
    rw [last, eq, node_last, (trim_spec a.base a.cap _).2]
    simp only [schedule, dite_eq_right hn]
    exact (min_le_left _ _).trans (by linarith only [a.base])

def path : ShiftGeom.Prices.Linear (a.schedule r) n L :=
  linear (a.node r) (a.schedule r) a.pos (a.pay r)

theorem at_layer (t : Fin n) :
    (a.path r).z (birth t.val) = a.full r t.succ :=
  (born (a.node r) t.isLt.le).trans (a.node_at r t)

theorem tail :
    mass ((a.path r).z (pre n)).val ≤ L-B ∧
    N n (a.full r (Fin.last n)) ((a.path r).z (pre n)) =
      min B (mass (a.full r (Fin.last n)).val) := by
  change mass (draw (a.node r) n (pre n)).val ≤ L-B ∧
    N n _ (draw (a.node r) n (pre n)) = _
  rw [right _ _ le_rfl, node_last]
  exact trim_spec a.base a.cap _

theorem continuous (j : Hist n) : Continuous (fun x => ((a.path r).z x).val j) :=
  coordinate _ _ _

theorem motion {i : ℕ} {x y : ℝ} (start : birth i ≤ x) (xy : x ≤ y) (finish : y ≤ pre n) :
    N (i+1) ((a.path r).z x) ((a.path r).z y) ≤
      (a.schedule r).value y - (a.schedule r).value x :=
  (ShiftGeom.Prices.walk (a.path r)).motion _ _ _ xy
    (fun _ hx hy => (a.schedule r).deep (start.trans hx) (hy.trans finish))

/-- A price at a fractional position can be re-extended by the canonical
single-child map without retaining any hidden future coordinates. -/
def label (x : ℝ) : Ball n L :=
  terminal (Nat.min_le_right ((a.schedule r).depth x) n)
    (observe ((a.schedule r).depth x) ((a.path r).z x)) (mass_observe _ _)

theorem label_mass (x : ℝ) : mass (a.label r x).val =
    mass (observe ((a.schedule r).depth x) ((a.path r).z x)) :=
  mass_extend _ _

theorem label_at {x : ℝ} {k : ℕ} (h : k ≤ (a.schedule r).depth x) :
    observe k (a.label r x) = observe k ((a.path r).z x) := by
  rw [← observe_comp h (a.label r x), ← observe_comp h ((a.path r).z x)]
  unfold label terminal
  simp only [observe, project_extend]

#print axioms path
#print axioms at_layer
#print axioms tail
#print axioms motion
#print axioms label_at

end Allocation
end ClockPath
end

