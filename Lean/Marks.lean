import MetricGeom
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! proof.tex 510–530. Reverse-time greedy marking of signed terminal prices.
The algorithm only looks at distances after projection to the current time. -/
noncomputable section
namespace Marks
open MetricGeom
set_option maxHeartbeats 600000

def theta : ℝ := 1 / 2^72

theorem theta_pos : 0 < theta := by unfold theta; positivity

variable {E : Type} {n : ℕ} {L : ℝ}

structure Selection (t : E → ℕ) (b : E → ℝ) (z : E → Ball n L)
    (M : Finset E) (pick : E → E) : Prop where
  mem : ∀ e, pick e ∈ M
  later : ∀ e, t e ≤ t (pick e)
  scale : ∀ e, b (pick e) = b e
  near : ∀ e, N (t e) (z e) (z (pick e)) ≤ theta * b e
  fix : ∀ a ∈ M, pick a = a
  sep : ∀ a ∈ M, ∀ c ∈ M, a ≠ c → b a = b c → t a ≤ t c →
    theta * b a < N (t a) (z a) (z c)

/-- Invariant on a suffix of the scan. The assignment is total for
convenience, with guarantees on precisely the already processed set. -/
structure On (t : E → ℕ) (b : E → ℝ) (z : E → Ball n L)
    (S M : Finset E) (pick : E → E) : Prop where
  sub : M ⊆ S
  covers : ∀ e ∈ S, pick e ∈ M ∧ t e ≤ t (pick e) ∧ b (pick e) = b e ∧
    N (t e) (z e) (z (pick e)) ≤ theta * b e
  fix : ∀ a ∈ M, pick a = a
  sep : ∀ a ∈ M, ∀ c ∈ M, a ≠ c → b a = b c → t a ≤ t c →
    theta * b a < N (t a) (z a) (z c)

theorem N_symm (r : ℕ) (x y : Ball n L) : N r x y = N r y x :=
  gap_symm _ _

/-- Induction inserts the earliest remaining endpoint after the later
ones. Ties are unrestricted. Marks already made are never reassigned. -/
theorem greedyOn (t : E → ℕ) (b : E → ℝ) (z : E → Ball n L) (S : Finset E)
    (hb : ∀ e ∈ S, 0 ≤ b e) :
    ∃ M : Finset E, ∃ pick : E → E, On t b z S M pick := by
  classical
  induction S using Finset.induction_on_min_value t with
  | empty =>
    exact ⟨∅,id,Finset.Subset.refl _,by simp,by simp,by simp⟩
  | insert a S ha earliest ih =>
    obtain ⟨M,f,h⟩ := ih (fun e he => hb e (Finset.mem_insert_of_mem he))
    have fresh (c : E) (hc : c ∈ M) : c ≠ a := fun e => ha (e ▸ h.sub hc)
    have late (c : E) (hc : c ∈ M) := earliest c (h.sub hc)
    by_cases reuse : ∃ c ∈ M, b c = b a ∧ N (t a) (z a) (z c) ≤ theta * b a
    · obtain ⟨c,hc,bc,near⟩ := reuse
      refine ⟨M,(fun e => if e = a then c else f e),?_,?_,?_,h.sep⟩
      · exact fun _ he => Finset.mem_insert_of_mem (h.sub he)
      · intro e he
        by_cases eq : e = a
        · subst e
          simpa using And.intro hc (And.intro (late c hc) (And.intro bc near))
        · simp only [ite_eq_right eq]
          exact h.covers e ((Finset.mem_insert.mp he).resolve_left eq)
      · intro y hy
        rw [ite_eq_right (fresh y hy), h.fix y hy]
    · have far (c : E) (hc : c ∈ M) (eq : b c = b a) :
          theta * b a < N (t a) (z a) (z c) :=
        lt_of_not_ge (fun hn => reuse ⟨c,hc,eq,hn⟩)
      refine ⟨insert a M,(fun e => if e = a then a else f e),Finset.insert_subset_insert a h.sub,
        ?_,?_,?_⟩
      · intro e he
        by_cases eq : e = a
        · subst e
          rw [ite_eq_left (show a = a from rfl)]
          refine ⟨Finset.mem_insert_self _ _, le_rfl, rfl, ?_⟩
          rw [N, gap_self]
          exact mul_nonneg theta_pos.le (hb a he)
        · simp only [ite_eq_right eq]
          obtain ⟨mem,rest⟩ := h.covers e ((Finset.mem_insert.mp he).resolve_left eq)
          exact ⟨Finset.mem_insert_of_mem mem,rest⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · simp
        · rw [ite_eq_right (fresh y hy'), h.fix y hy']
      · intro y hy c hc ne same le
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact far c ((Finset.mem_insert.mp hc).resolve_left (Ne.symm ne)) same.symm
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · have tie := le_antisymm le (late y hy')
          rw [tie, same, N_symm]
          exact far y hy' same
        · exact h.sep y hy' c hc' ne same le

theorem greedy [Fintype E] (t : E → ℕ) (b : E → ℝ) (z : E → Ball n L)
    (hb : ∀ e, 0 ≤ b e) :
    ∃ M : Finset E, ∃ pick : E → E, Selection t b z M pick := by
  obtain ⟨M,f,h⟩ := greedyOn t b z Finset.univ (fun e _ => hb e)
  have all (e : E) := h.covers e (Finset.mem_univ _)
  exact ⟨M,f, fun e => (all e).1, fun e => (all e).2.1, fun e => (all e).2.2.1,
    fun e => (all e).2.2.2, h.fix, h.sep⟩

#print axioms greedyOn
#print axioms greedy

variable {t : E → ℕ} {b : E → ℝ} {z : E → Ball n L} {M : Finset E} {pick : E → E}

namespace Selection
variable (h : Selection t b z M pick)
include h

theorem sep_min (a : E) (ha : a ∈ M) (c : E) (hc : c ∈ M)
    (ne : a ≠ c) (same : b a = b c) :
    theta * b a < N (min (t a) (t c)) (z a) (z c) := by
  rcases le_total (t a) (t c) with le | le
  · rw [min_eq_left le]
    exact h.sep _ ha _ hc ne same le
  · rw [min_eq_right le, N_symm, same]
    exact h.sep _ hc _ ha (Ne.symm ne) same.symm le

theorem near_project (e : E) (he : t e ≤ n) :
    gap (project he (z e).val) (project he (z (pick e)).val) ≤ theta * b e := by
  rw [← N_at he]
  exact h.near e

theorem sep_project (a : E) (ha : a ∈ M) (c : E) (hc : c ∈ M)
    (ne : a ≠ c) (same : b a = b c) (le : t a ≤ t c) (hn : t c ≤ n) :
    theta * b a < gap (project (le.trans hn) (z a).val)
      (project le (project hn (z c).val)) := by
  rw [project_comp, ← N_at (le.trans hn)]
  exact h.sep a ha c hc ne same le

theorem image [Fintype E] [DecidableEq E] : Finset.univ.image pick = M := by
  ext a
  constructor
  · intro ha
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    exact h.mem _
  · exact fun ha => Finset.mem_image.mpr ⟨a,Finset.mem_univ a,h.fix a ha⟩

theorem idempotent (e : E) : pick (pick e) = pick e := h.fix _ (h.mem e)

theorem same_label {x y : E} (he : pick x = pick y) : b x = b y :=
  (h.scale x).symm.trans ((congrArg b he).trans (h.scale y))

/-- An actual two-endpoint depth cannot collapse to one label when
the retained gap is larger than twice the covering radius. -/
theorem distinct {x y : E} (ht : t x = t y) (hb : b x = b y)
    (hg : 2 * b x < 5 * N (t x) (z x) (z y)) : pick x ≠ pick y := by
  intro e
  have a := h.near x
  have c := h.near y
  rw [← ht, ← hb, ← e, N_symm] at c
  have tri : N (t x) (z x) (z y) ≤
      N (t x) (z x) (z (pick x)) + N (t x) (z (pick x)) (z y) := gap_tri _ _ _
  have nn : 0 ≤ N (t x) (z x) (z (pick x)) := gap_nonneg _ _
  unfold theta at a c
  linarith
end Selection

/-- One scale and at most two marks per depth follow from the
corresponding endpoint property. No bound on all endpoints is implicit. -/
theorem at_most_two (M : Finset E) (t : E → ℕ) (s : ℕ) (x y : E)
    (ends : ∀ e, t e = s → e = x ∨ e = y) :
    (M.filter (fun e => t e = s)).card ≤ 2 := by
  classical
  apply le_trans _ (Finset.card_le_two (a := x) (b := y))
  apply Finset.card_le_card
  intro e he
  simpa only [Finset.mem_insert, Finset.mem_singleton] using ends e (Finset.mem_filter.mp he).2

/-- Estimate the error of replacing the two actual signed vectors. -/
theorem charge_gap {I : Type} [Fintype I] {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (x y x' y' : I → ℝ) :
    gap (charge α β x y) (charge α β x' y') ≤ α * gap x x' + β * gap y y' := by
  have e : charge α β x y - charge α β x' y' =
      (fun i => α * (x-x') i) - (fun i => β * (y-y') i) := by
    funext i
    simp only [Pi.sub_apply, charge]
    ring
  have h := gap_le (fun i => α * (x-x') i) (fun i => β * (y-y') i)
  rw [mass_scale, mass_scale, abs_of_nonneg ha, abs_of_nonneg hb] at h
  unfold gap
  rw [e]
  exact h

/-- The label of an endpoint is a terminal price, observed at the
original depth. At legal depths this reads exactly the projection. -/
def error (t : E → ℕ) (z : E → Ball n L) (pick : E → E)
    (x y : E) (α β : ℝ) :=
  gap (charge α β (observe (t x) (z x)) (observe (t x) (z y)))
    (charge α β (observe (t x) (z (pick x))) (observe (t x) (z (pick y))))

theorem error_at (t : E → ℕ) (z : E → Ball n L) (pick : E → E)
    (x y : E) (α β : ℝ) (ht : t x ≤ n) :
    error t z pick x y α β =
      gap (charge α β (project ht (z x).val) (project ht (z y).val))
        (charge α β (project ht (z (pick x)).val) (project ht (z (pick y)).val)) := by
  have aux (k : ℕ) (hk : k ≤ n) (eq : k = t x) :
      gap (charge α β (project hk (z x).val) (project hk (z y).val))
        (charge α β (project hk (z (pick x)).val) (project hk (z (pick y)).val)) =
      gap (charge α β (project ht (z x).val) (project ht (z y).val))
        (charge α β (project ht (z (pick x)).val) (project ht (z (pick y)).val)) := by
    subst k
    rfl
  exact aux _ (Nat.min_le_right _ _) (Nat.min_eq_left ht)

theorem Selection.error_le (h : Selection t b z M pick) (x y : E)
    (ht : t x = t y) (hs : b x = b y) {α β : ℝ}
    (ha : 0 ≤ α ∧ α ≤ 1/2) (hb : 0 ≤ β ∧ β ≤ 1/2) :
    error t z pick x y α β ≤ theta * b x := by
  have a := h.near x
  have c := h.near y
  rw [← ht, ← hs] at c
  have an : 0 ≤ N (t x) (z x) (z (pick x)) := gap_nonneg _ _
  have cn : 0 ≤ N (t x) (z y) (z (pick y)) := gap_nonneg _ _
  unfold error
  apply (charge_gap ha.1 hb.1 _ _ _ _).trans
  change α * N (t x) (z x) (z (pick x)) + β * N (t x) (z y) (z (pick y)) ≤ _
  linarith only [a,c,mul_le_mul_of_nonneg_right ha.2 an,mul_le_mul_of_nonneg_right hb.2 cn]

#print axioms Selection.sep_min
#print axioms Selection.sep_project
#print axioms Selection.distinct
#print axioms Selection.error_le

variable {T : Type}

open Classical in
/-- All uses of a label, counted with the actual d at the depth of use.
Zero is included so the definition also covers an unused label. -/
def uses (I : Finset T) (d : T → ℝ) (left right : T → E)
    (pick : E → E) (a : E) : Finset ℝ :=
  insert 0 ((I.filter fun i => pick (left i) = a ∨ pick (right i) = a).image d)

theorem uses_zero (I : Finset T) (d : T → ℝ) (left right : T → E)
    (pick : E → E) (a : E) : 0 ∈ uses I d left right pick a := by
  classical
  exact Finset.mem_insert_self _ _

def weight (I : Finset T) (d : T → ℝ) (left right : T → E) (pick : E → E) (a : E) :=
  (uses I d left right pick a).max' ⟨0,uses_zero _ _ _ _ _ _⟩

theorem weight_nonneg (I : Finset T) (d : T → ℝ) (left right : T → E)
    (pick : E → E) (a : E) : 0 ≤ weight I d left right pick a :=
  Finset.le_max' _ _ (uses_zero _ _ _ _ _ _)

theorem le_weight {I : Finset T} {d : T → ℝ} {left right : T → E}
    {a : E} {i : T} (hi : i ∈ I) (used : pick (left i) = a ∨ pick (right i) = a) :
    d i ≤ weight I d left right pick a := by
  classical
  have mem : d i ∈ uses I d left right pick a :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,used⟩,rfl⟩)
  exact Finset.le_max' _ _ mem

theorem Selection.weight_le (h : Selection t b z M pick)
    {I : Finset T} {d : T → ℝ} {left right : T → E}
    (hs : ∀ i ∈ I, b (left i) = b (right i))
    (hd : ∀ i ∈ I, d i ≤ b (left i)) (a : E) (ha : 0 ≤ b a) :
    weight I d left right pick a ≤ b a := by
  classical
  apply Finset.max'_le
  intro v hv
  unfold uses at hv
  rcases Finset.mem_insert.mp hv with rfl | hu
  · exact ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hi,used⟩ := Finset.mem_filter.mp hi
  rcases used with e | e
  · rw [← e,h.scale]
    exact hd i hi
  · rw [← e,h.scale,← hs i hi]
    exact hd i hi

/-- Numeric absorption. The error coefficient after multiplication by
2^62 is exactly 1/512. -/
theorem absorb {D W err Z : ℝ} (nonneg : 0 ≤ D)
    (terminal : D ≤ 2^62 * (W + err)) (labels : W ≤ Z)
    (small : err ≤ 2 * theta * D) : D ≤ 2^63 * Z := by
  unfold theta at small
  linarith only [nonneg,terminal,labels,small]

/-- A set of depths with the two endpoints of each depth in E.
No assertion about the terminal-label lemma is hidden in this input. -/
structure Depths (I : Finset T) (t : E → ℕ) (b : E → ℝ) (left right : T → E)
    (α β d : T → ℝ) : Prop where
  time : ∀ i ∈ I, t (left i) = t (right i)
  scale : ∀ i ∈ I, b (left i) = b (right i)
  lo : ∀ i ∈ I, b (left i) / 2 < d i
  hi : ∀ i ∈ I, d i ≤ b (left i)
  first : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ 1/2
  second : ∀ i ∈ I, 0 ≤ β i ∧ β i ≤ 1/2

variable {I : Finset T} {left right : T → E} {α β d : T → ℝ}

theorem Selection.errors (h : Selection t b z M pick)
    (p : Depths I t b left right α β d) :
    (∑ i ∈ I, error t z pick (left i) (right i) (α i) (β i)) ≤
      2 * theta * ∑ i ∈ I, d i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply (h.error_le _ _ (p.time i hi) (p.scale i hi) (p.first i hi) (p.second i hi)).trans
  have e := mul_lt_mul_of_pos_left (p.lo i hi) theta_pos
  linarith only [e]

/-- Equation (marks), conditional only on the corresponding application
of the terminal-label inequality and the stated local hypotheses. -/
theorem Selection.bound (h : Selection t b z M pick)
    (p : Depths I t b left right α β d) (hb : ∀ e, 0 ≤ b e)
    (terminal : (∑ i ∈ I, d i) ≤ 2^62 *
      ((∑ a ∈ M, weight I d left right pick a) +
       ∑ i ∈ I, error t z pick (left i) (right i) (α i) (β i))) :
    (∑ i ∈ I, d i) ≤ 2^63 * ∑ a ∈ M, b a := by
  apply absorb _ terminal _ (h.errors p)
  · exact Finset.sum_nonneg fun i hi =>
      (div_nonneg (hb (left i)) (by norm_num : (0:ℝ) ≤ 2)).trans (p.lo i hi).le
  · exact Finset.sum_le_sum fun a _ => h.weight_le p.scale p.hi a (hb a)

theorem greedy_bound [Fintype E] (t : E → ℕ) (b : E → ℝ) (z : E → Ball n L)
    (hb : ∀ e, 0 ≤ b e) (p : Depths I t b left right α β d)
    (terminal : ∀ (M : Finset E) (pick : E → E), Selection t b z M pick →
      (∑ i ∈ I, d i) ≤ 2^62 * ((∑ a ∈ M, weight I d left right pick a) +
        ∑ i ∈ I, error t z pick (left i) (right i) (α i) (β i))) :
    ∃ M : Finset E, ∃ pick : E → E, Selection t b z M pick ∧
      (∑ i ∈ I, d i) ≤ 2^63 * ∑ a ∈ M, b a := by
  obtain ⟨M,f,h⟩ := greedy t b z hb
  exact ⟨M,f,h,h.bound p hb (terminal M f h)⟩

#print axioms Selection.weight_le
#print axioms Selection.errors
#print axioms absorb
#print axioms Selection.bound
#print axioms greedy_bound

/-- Two endpoints per observation, with injective observation times.
This specializes directly to the pair (depth, side). -/
theorem depth_pair (time : T → ℕ) (ht : Function.Injective time)
    (M : Finset (T × Bool)) (i : T) :
    (M.filter (fun e => time e.1 = time i)).card ≤ 2 := by
  apply at_most_two M (fun e => time e.1) (time i) (i,true) (i,false)
  rintro ⟨j,s⟩ eq
  have e : j = i := ht eq
  subst j
  cases s <;> simp

theorem scale_at_depth (time : T → ℕ) (ht : Function.Injective time)
    (scale : T → ℝ) (x y : T × Bool) (he : time x.1 = time y.1) :
    scale x.1 = scale y.1 := congrArg scale (ht he)

#print axioms depth_pair
#print axioms error_at
end Marks
end
