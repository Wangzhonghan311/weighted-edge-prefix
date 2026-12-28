import Spec
import Radii
import MetricGeom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Finite solution of (share), Section "Successive radii on the same rows".
Rows form a finite type. A table of n steps has n+1 full times.
We use injectivity in finite dimension instead of an infinite series.
-/
noncomputable section
open Finset
namespace RadiusGeom

variable {ι : Type} [Fintype ι] {T : ℕ} {D K B : ℝ}

/-- All geometric input is at the *end* of a step. -/
def near (ρ : ι → ι → ℝ) (r : ι → ℝ) (i : ι) : Finset ι :=
  univ.filter fun j => 8 * ρ i j < r i

def ball (ρ : ι → ι → ℝ) (r : ι → ℝ) (i : ι) : Finset ι :=
  univ.filter fun j => ρ i j < r i

structure Geometry (T : ℕ) (ρ : ι → ι → ℝ) (r : ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ ρ i j
  triangle : ∀ i j h, ρ i j ≤ ρ i h + ρ j h
  population : ∀ i, (ball ρ r i).card < T

section Columns
variable [DecidableEq ι]

def column (N : ι → Finset ι) (j : ι) : Finset ι :=
  univ.filter fun i => j ∈ N i

/-- The centers containing j are in the old strict ball of a largest center. -/
theorem column_lt {ρ : ι → ι → ℝ} {r : ι → ℝ}
    (ht : 0 < T) (g : Geometry T ρ r) (j : ι) :
    (column (near ρ r) j).card < T := by
  let C := column (near ρ r) j
  by_cases h : C.Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image C r h
    have close (l) (hl : l ∈ C) : 8 * ρ l j < r l :=
      (mem_filter.mp (mem_filter.mp hl).2).2
    have sub : C ⊆ ball ρ r i := by
      intro l hl
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      linarith only [g.triangle i l j, g.nonneg i j, close i hi, close l hl, hmax l hl]
    exact lt_of_le_of_lt (card_le_card sub) (g.population i)
  · change C.card < T
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact ht

def flow (N : ι → Finset ι) (D : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (1 / D) * ∑ j ∈ N i, x j

/-- Exact column accounting, including repeated membership in different lists. -/
theorem column_sum (N : ι → Finset ι) (D : ℝ) (x : ι → ℝ) :
    ∑ i, flow N D x i = ∑ j, ((column N j).card / D) * x j := by
  unfold flow
  rw [← mul_sum]
  have rep (i : ι) : ∑ j ∈ N i, x j = ∑ j, if j ∈ N i then x j else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [rep]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  unfold column
  ring

variable {N : ι → Finset ι} {q : ℝ}

theorem flow_mass (hc : ∀ j, (column N j).card / D ≤ q)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i, flow N D x i ≤ q * ∑ i, x i := by
  rw [column_sum, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hx j)

def residual (N : ι → Finset ι) (D : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := x i - flow N D x i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, flow, sum_add_distrib]
    ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, flow, RingHom.id_apply, ← mul_sum]
    ring

/-- If x ≥ A x, its negative part p satisfies p ≤ A p. A column
contraction forces p = 0. No sign or norm bound on x is assumed. -/
theorem residual_nonneg (hd : 0 < D) (hq : q < 1)
    (hc : ∀ j, (column N j).card / D ≤ q)
    {x : ι → ℝ} (h : ∀ i, 0 ≤ residual N D x i) : ∀ i, 0 ≤ x i := by
  let p (i : ι) := max (-x i) 0
  have hp (i) : 0 ≤ p i := le_max_right _ _
  have hh (i) : p i ≤ flow N D p i := by
    apply max_le
    · have hx : flow N D x i ≤ x i := sub_nonneg.mp (h i)
      have cmp : -flow N D x i ≤ flow N D p i := by
        unfold flow
        rw [← mul_neg, ← sum_neg_distrib]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun j _ => le_max_left (-x j) 0) (by positivity)
      exact (neg_le_neg hx).trans cmp
    · exact mul_nonneg (by positivity) (sum_nonneg fun j _ => hp j)
  have hsmall := (sum_le_sum (s := univ) fun i _ => hh i).trans (flow_mass hc hp)
  have hz : (∑ i, p i) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => hp i)
    by_contra! hpos
    exact (not_lt_of_ge hsmall) (mul_lt_of_lt_one_left hpos hq)
  intro i
  have hi := (sum_eq_zero_iff_of_nonneg fun j _ => hp j).mp hz i (mem_univ i)
  have hneg : -x i ≤ p i := le_max_left _ _
  linarith only [hi, hneg]

/-- Solvability and uniqueness among *all* real solutions. -/
theorem solve (hd : 0 < D) (hq : q < 1)
    (hc : ∀ j, (column N j).card / D ≤ q)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ x : ι → ℝ, (∀ i, x i = b i + flow N D x i) ∧
      (∀ i, 0 ≤ x i) ∧ (∀ y, (∀ i, y i = b i + flow N D y i) → y = x) ∧
      (1 - q) * (∑ i, x i) ≤ ∑ i, b i := by
  have cmp (x y : ι → ℝ) (h : residual N D x = residual N D y) :
      ∀ i, y i ≤ x i := by
    have h0 : residual N D (x - y) = 0 := by rw [map_sub, h, sub_self]
    exact fun i => sub_nonneg.mp
      (residual_nonneg hd hq hc (x := x - y) (by rw [h0]; exact fun _ => le_rfl) i)
  have inj : Function.Injective (residual N D) := by
    intro x y eq
    exact funext fun i => le_antisymm (cmp y x eq.symm i) (cmp x y eq i)
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective inj b
  have nn := residual_nonneg hd hq hc (x := x) (by rw [hx]; exact hb)
  have eq (i) : x i = b i + flow N D x i := sub_eq_iff_eq_add.mp (congrFun hx i)
  refine ⟨x, eq, nn, ?_, ?_⟩
  · intro y hy
    apply inj
    rw [hx]
    exact funext fun i => sub_eq_iff_eq_add.mpr (hy i)
  · have he := congrArg (fun v : ι → ℝ => ∑ i, v i) hx
    change (∑ i, (x i - flow N D x i)) = ∑ i, b i at he
    rw [sum_sub_distrib] at he
    linarith only [he, flow_mass hc nn]

#print axioms column_sum
#print axioms column_lt
#print axioms solve
end Columns

/-- The inequalities used by the budget and by Check.backwards. -/
structure Params (T : ℕ) (D K : ℝ) : Prop where
  positive : 0 < T
  room : 2 * (T : ℝ) ≤ D
  large : 8 * (1 + D) ≤ K

variable {ρ : ι → ι → ℝ} {r s L x : ι → ℝ}

theorem Params.one (p : Params T D K) : (1 : ℝ) ≤ T := by
  exact_mod_cast p.positive

theorem Params.posD (p : Params T D K) : 0 < D := by linarith [p.one, p.room]
theorem Params.posK (p : Params T D K) : 1 ≤ K := by linarith [p.posD, p.large]
theorem Params.small (p : Params T D K) : (T : ℝ) / D ≤ 1 / 2 := by
  rw [div_le_iff₀ p.posD]
  linarith [p.room]

def denom (T : ℕ) : ℝ := 2^30 * (T : ℝ)^4

theorem paperParams (ht : 2 ≤ T) : Params T (denom T) ((denom T)^4) := by
  have ht' : (2 : ℝ) ≤ T := by exact_mod_cast ht
  have hpow : (T : ℝ) ≤ (T : ℝ)^4 := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ T by linarith) (show 1 ≤ 4 by decide)
  have room : 2 * (T : ℝ) ≤ denom T := by unfold denom; linarith
  refine ⟨by omega, room, ?_⟩
  have big : 4 ≤ denom T := by linarith
  have cub := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) big 3
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
  linarith only [big, mul_le_mul_of_nonneg_right cub (show 0 ≤ denom T by linarith)]

/-- The inhomogeneous term is independent of x. -/
def source (D K : ℝ) (r s L : ι → ℝ) (i : ι) :=
  (1 + 2 / K) * L i + max (s i - r i) 0 / D

def Equation (D K : ℝ) (ρ : ι → ι → ℝ) (r s L x : ι → ℝ) : Prop :=
  ∀ i, x i = (1 + 2 / K) * L i + max (s i - r i) 0 / D +
    (1 / D) * ∑ j ∈ near ρ s i, x j

structure Step (T : ℕ) (D K : ℝ) (ρ : ι → ι → ℝ) (r s L x : ι → ℝ) : Prop where
  equation : Equation D K ρ r s L x
  unique : ∀ y, Equation D K ρ r s L y → y = x
  nonneg : ∀ i, 0 ≤ x i
  dominates : ∀ i, L i ≤ x i
  lower : ∀ i, r i ≤ s i + x i
  upper : ∀ i, s i ≤ r i + D * x i
  neighbor : ∀ i j, 8 * ρ i j < s i → x j ≤ D * x i
  mass : (1 - (T : ℝ) / D) * (∑ i, x i) ≤
    (1 + 2 / K) * (∑ i, L i) + (1 / D) * ∑ i, max (s i - r i) 0

theorem column_bound [DecidableEq ι] (p : Params T D K) (g : Geometry T ρ s) (j : ι) :
    ((column (near ρ s) j).card : ℝ) / D < T / D :=
  (div_lt_div_iff_of_pos_right p.posD).mpr (Nat.cast_lt.mpr (column_lt p.positive g j))

/-- Construct all simultaneous new lengths at this step. The only drop bound
required is the one already true *before* solving. -/
theorem solveStep (p : Params T D K) (g : Geometry T ρ s)
    (hL : ∀ i, 0 ≤ L i) (drop : ∀ i, r i - s i ≤ L i) :
    ∃ x, Step T D K ρ r s L x := by
  classical
  have hd := p.posD
  have hk : 0 < K := by linarith [p.posK]
  have decomp (i) : L i + max (s i - r i) 0 / D ≤ source D K r s L i := by
    unfold source
    linarith only [mul_nonneg (show 0 ≤ 2 / K by positivity) (hL i)]
  have rise (i) : 0 ≤ max (s i - r i) 0 / D :=
    div_nonneg (le_max_right _ _) hd.le
  have hb (i) := (add_nonneg (hL i) (rise i)).trans (decomp i)
  obtain ⟨x, eq, nn, uniq, mass⟩ := solve hd (lt_of_le_of_lt p.small (by norm_num))
    (fun j => (column_bound p g j).le) _ hb
  have fnn (i) : 0 ≤ flow (near ρ s) D x i :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => nn j)
  have paid (i) : L i + max (s i - r i) 0 / D ≤ x i :=
    (decomp i).trans ((le_add_of_nonneg_right (fnn i)).trans_eq (eq i).symm)
  have dom (i) := (le_add_of_nonneg_right (rise i)).trans (paid i)
  refine ⟨x, eq, uniq, nn, dom, ?_, ?_, ?_, ?_⟩
  · intro i
    linarith only [drop i, dom i]
  · intro i
    have h : max (s i - r i) 0 / D ≤ x i :=
      (le_add_of_nonneg_left (hL i)).trans (paid i)
    linarith only [(div_le_iff₀ hd).mp h, le_max_left (s i - r i) 0]
  · intro i j hij
    have mem : j ∈ near ρ s i := mem_filter.mpr ⟨mem_univ _, hij⟩
    have h : flow (near ρ s) D x i ≤ x i :=
      (le_add_of_nonneg_left (hb i)).trans_eq (eq i).symm
    unfold flow at h
    rw [one_div, inv_mul_le_iff₀ hd] at h
    exact (single_le_sum (f := x) (fun k _ => nn k) mem).trans h
  · unfold source at mass
    rw [sum_add_distrib, ← mul_sum] at mass
    simpa only [div_eq_mul_inv, one_mul, mul_comm (D⁻¹), sum_mul] using mass

/-- Feed the constructed lengths into the actual backwards score lemma.
Motion and the projected triangle are the remaining metric inputs. -/
theorem Step.backwards (h : Step T D K ρ r s L x) (p : Params T D K)
    (i j : ι) {c d d' lag z : ℝ} (cost : d ≤ d' + L i)
    (tri : ρ i j ≤ d' + lag) (hs : Check.Pass D K (s i) c d' lag z) :
    Check.Pass D K (r i) c d (lag + x j) (z + x i) :=
  Check.backwards p.large p.posK (h.nonneg i) (h.lower i) (h.upper i)
    (by linarith only [cost, h.dominates i]) tri (h.neighbor i j) hs

#print axioms paperParams
#print axioms column_bound
#print axioms solveStep
#print axioms Step.backwards


section Tables
variable {n : ℕ}

/-- Rows of a table are indexed by the second argument. -/
def total (L : Fin n → ι → ℝ) : ℝ := ∑ t, ∑ i, L t i
def budget (B : ℝ) (L : Fin n → ι → ℝ) : ℝ := Fintype.card ι * B + total L
def withTails (B : ℝ) (L : Fin n → ι → ℝ) : ℝ := 3 * Fintype.card ι * B + total L
def change (R : Fin (n+1) → ι → ℝ) (t : Fin n) (i : ι) :=
  R t.succ i - R t.castSucc i
def rises (R : Fin (n+1) → ι → ℝ) := total (fun t i => max (change R t i) 0)
def variation (R : Fin (n+1) → ι → ℝ) := total (fun t i => |change R t i|)

variable {R : Fin (n+1) → ι → ℝ} {L X : Fin n → ι → ℝ}
  {dist : Fin (n+1) → ι → ι → ℝ}

theorem total_nonneg (hL : ∀ t i, 0 ≤ L t i) : 0 ≤ total L :=
  sum_nonneg fun t _ => sum_nonneg fun i _ => hL t i

theorem budget_nonneg (hB : 0 ≤ B) (hL : ∀ t i, 0 ≤ L t i) : 0 ≤ budget B L :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (total_nonneg hL)

omit [Fintype ι] in
theorem telescope (R : Fin (n+1) → ι → ℝ) (i : ι) :
    ∑ t, change R t i = R (Fin.last n) i - R 0 i := by
  unfold change
  rw [sum_sub_distrib]
  have h := (Fin.sum_univ_succ (fun t => R t i)).symm.trans
    (Fin.sum_univ_castSucc (fun t => R t i))
  linarith only [h]

omit [Fintype ι] in
/-- The drop bound alone controls both sums. Only endpoint bounds are used. -/
theorem row_variation (i : ι) (start : 0 ≤ R 0 i) (stop : R (Fin.last n) i ≤ 4*B)
    (nn : ∀ t, 0 ≤ L t i) (drop : ∀ t : Fin n, R t.castSucc i - R t.succ i ≤ L t i) :
    (∑ t, max (change R t i) 0) ≤ 4*B + (∑ t, L t i) ∧
    (∑ t, |change R t i|) ≤ 4*B + 2*(∑ t, L t i) := by
  have dec (t : Fin n) : -change R t i ≤ L t i := by
    unfold change
    linarith only [drop t]
  have hr (t : Fin n) : max (change R t i) 0 ≤ change R t i + L t i := by
    exact max_le (le_add_of_nonneg_right (nn t)) (by linarith only [dec t])
  have hv (t : Fin n) : |change R t i| ≤ change R t i + 2 * L t i := by
    exact abs_le.mpr ⟨by linarith only [dec t], by linarith only [nn t]⟩
  constructor
  · have h := sum_le_sum (s := univ) fun t _ => hr t
    rw [sum_add_distrib, telescope] at h
    linarith only [start, stop, h]
  · have h := sum_le_sum (s := univ) fun t _ => hv t
    rw [sum_add_distrib, telescope, ← mul_sum] at h
    linarith only [start, stop, h]

theorem variation_budget (start : ∀ i, 0 ≤ R 0 i) (stop : ∀ i, R (Fin.last n) i ≤ 4*B)
    (nn : ∀ t i, 0 ≤ L t i) (drop : ∀ (t : Fin n) i, R t.castSucc i - R t.succ i ≤ L t i) :
    rises R ≤ 4 * Fintype.card ι * B + total L ∧
    variation R ≤ 4 * Fintype.card ι * B + 2 * total L := by
  have perRow (i) := row_variation i (start i) (stop i) (fun t => nn t i) (fun t => drop t i)
  have h := sum_le_sum (s := univ) fun i _ => (perRow i).1
  have h' := sum_le_sum (s := univ) fun i _ => (perRow i).2
  rw [sum_comm, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm (f := fun i t => L t i)] at h
  rw [sum_comm, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    sum_comm (f := fun i t => L t i)] at h'
  unfold rises variation total
  constructor
  · linarith only [h]
  · linarith only [h']

/-- All old data are finite arrays. No new lengths appear in this predicate. -/
structure Input (T : ℕ) (B : ℝ) (dist : Fin (n+1) → ι → ι → ℝ)
    (R : Fin (n+1) → ι → ℝ) (L : Fin n → ι → ℝ) : Prop where
  B_nonneg : 0 ≤ B
  nonneg : ∀ t i, 0 ≤ L t i
  start : ∀ i, 0 ≤ R 0 i
  stop : ∀ i, R (Fin.last n) i ≤ 4*B
  drop : ∀ (t : Fin n) i, R t.castSucc i - R t.succ i ≤ L t i
  geom : ∀ t : Fin n, Geometry T (dist t.succ) (R t.succ)

theorem aggregate (steps : ∀ t : Fin n, Step T D K (dist t.succ) (R t.castSucc)
    (R t.succ) (L t) (X t)) :
    (1 - (T : ℝ) / D) * total X ≤ (1 + 2 / K) * total L + (1 / D) * rises R := by
  have h := sum_le_sum (s := univ) fun t _ => (steps t).mass
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  exact h

/-- Scalar part of the comparison in the paper. -/
theorem factor (p : Params T D K) :
    (1 + 2 / K + 4 / D) / (1 - (T : ℝ) / D) ≤ 1 + 20 * T / D := by
  have hd := p.posD
  have a : 2 / K ≤ 2 * ((T : ℝ) / D) := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_left (by norm_num) hd (show D ≤ K by linarith [p.large])).trans
      ((div_le_div_iff_of_pos_right hd).mpr (by linarith [p.one]))
  have b : 4 / D ≤ 4 * ((T : ℝ) / D) := by
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hd).mpr (by linarith [p.one])
  have c : 0 ≤ (T : ℝ) / D := by positivity
  have d := mul_le_mul_of_nonneg_left p.small c
  rw [div_le_iff₀ (by linarith [p.small] : 0 < 1 - (T : ℝ) / D), mul_div_assoc]
  linarith only [a, b, c, d]

theorem length_bound (p : Params T D K) (inp : Input T B dist R L)
    (steps : ∀ t : Fin n, Step T D K (dist t.succ) (R t.castSucc)
      (R t.succ) (L t) (X t)) :
    budget B X ≤ (1 + 2 / K + 4 / D) / (1 - (T : ℝ) / D) * budget B L := by
  have hd := p.posD
  have hk : 0 < K := by linarith [p.posK]
  have hm : 0 ≤ (Fintype.card ι : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) inp.B_nonneg
  have rise := (variation_budget inp.start inp.stop inp.nonneg inp.drop).1
  have hh := mul_le_mul_of_nonneg_left rise (show 0 ≤ 1 / D by positivity)
  have hq := mul_nonneg (show 0 ≤ (T : ℝ) / D by positivity) hm
  have hK := mul_nonneg (show 0 ≤ 2 / K by positivity) hm
  have hL := mul_nonneg (show 0 ≤ 1 / D by positivity) (total_nonneg inp.nonneg)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith [p.small] : 0 < 1 - (T : ℝ) / D)]
  unfold budget
  have hd4 : 4 / D = 4 * (1 / D) := by ring
  rw [hd4]
  linarith only [hh, hq, hK, hL, aggregate steps]

structure Round (T : ℕ) (D K B : ℝ) (dist : Fin (n+1) → ι → ι → ℝ)
    (R : Fin (n+1) → ι → ℝ) (L X : Fin n → ι → ℝ) : Prop where
  step : ∀ t : Fin n, Step T D K (dist t.succ) (R t.castSucc) (R t.succ) (L t) (X t)
  sharp : budget B X ≤ (1 + 2 / K + 4 / D) / (1 - (T : ℝ) / D) * budget B L
  growth : budget B X ≤ (1 + 20 * T / D) * budget B L
  up : rises R ≤ 4 * Fintype.card ι * B + total L
  var : variation R ≤ 4 * Fintype.card ι * B + 2 * total L

theorem solveRound (p : Params T D K) (inp : Input T B dist R L) :
    ∃ X, Round T D K B dist R L X := by
  have solveAt (t : Fin n) := solveStep p (inp.geom t) (inp.nonneg t) (inp.drop t)
  obtain ⟨X, steps⟩ := Classical.axiomOfChoice solveAt
  have bound := length_bound p inp steps
  have var := variation_budget inp.start inp.stop inp.nonneg inp.drop
  exact ⟨X, steps, bound, bound.trans (mul_le_mul_of_nonneg_right (factor p)
    (budget_nonneg inp.B_nonneg inp.nonneg)), var.1, var.2⟩

#print axioms variation_budget
#print axioms solveRound
end Tables


section Control
variable {n : ℕ} {δ L A X : Fin n → ι → ℝ}
    {R : Fin (n+1) → ι → ℝ} {dist : Fin (n+1) → ι → ι → ℝ}

/-- The sum of the D⁻¹-weighted absolute changes up to the new round. -/
def accrue (A : Fin n → ι → ℝ) (D : ℝ) (R : Fin (n+1) → ι → ℝ) :=
  fun t i => A t i + (1 / D) * |change R t i|

def adjusted (X A : Fin n → ι → ℝ) (R : Fin (n+1) → ι → ℝ) :=
  fun t i => X t i + |change R t i| + A t i

theorem accrue_total (A : Fin n → ι → ℝ) (D : ℝ) (R : Fin (n+1) → ι → ℝ) :
    total (accrue A D R) = total A + (1 / D) * variation R := by
  simp only [total, accrue, variation, sum_add_distrib, ← mul_sum]

theorem adjusted_total (X A : Fin n → ι → ℝ) (R : Fin (n+1) → ι → ℝ) :
    total (adjusted X A R) = total X + variation R + total A := by
  simp only [total, adjusted, variation, sum_add_distrib]

/-- A finite potential replaces the geometric series over rounds. On halving
T the available slack 1/T at least doubles. W is budget B δ. -/
structure Control (T : ℕ) (B : ℝ) (δ L A : Fin n → ι → ℝ) : Prop where
  positive : 0 < T
  B_nonneg : 0 ≤ B
  motion : ∀ t i, 0 ≤ δ t i
  dominates : ∀ t i, 3 * δ t i ≤ L t i
  accrued : ∀ t i, 0 ≤ A t i
  size : budget B L ≤ (3 + 1 / (T : ℝ)) * budget B δ
  weighted : total A ≤ (8 / (T : ℝ)) * budget B δ

theorem initialControl (hB : 0 ≤ B) (hm : ∀ t i, 0 ≤ δ t i) :
    Control (Fintype.card ι + 1) B δ (fun t i => 3 * δ t i) 0 := by
  have nn := budget_nonneg hB hm
  refine ⟨by omega, hB, hm, fun _ _ => le_rfl, fun _ _ => le_rfl, ?_, ?_⟩
  · have add := mul_nonneg (show 0 ≤ 1 / ((Fintype.card ι + 1 : ℕ) : ℝ) by positivity) nn
    have base : 0 ≤ (Fintype.card ι : ℝ) * B := mul_nonneg (by positivity) hB
    simp only [budget, total, ← mul_sum] at add ⊢
    linarith only [base, add]
  · have h : total (0 : Fin n → ι → ℝ) = 0 := by simp [total]
    rw [h]
    exact mul_nonneg (by positivity) nn

theorem Control.nonneg (c : Control T B δ L A) (t i) : 0 ≤ L t i := by
  linarith only [c.motion t i, c.dominates t i]

theorem Control.six (c : Control T B δ L A) : budget B L ≤ 6 * budget B δ := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast c.positive
  have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) zero_lt_one ht
  exact c.size.trans (mul_le_mul_of_nonneg_right (by linarith) (budget_nonneg c.B_nonneg c.motion))

theorem Control.tails (c : Control T B δ L A) : withTails B L ≤ 8 * budget B δ := by
  have h := c.six
  unfold withTails budget at *
  linarith only [h, total_nonneg c.motion]

theorem Control.sixteen (c : Control T B δ L A)
    (v : variation R ≤ 4 * Fintype.card ι * B + 2 * total L) :
    variation R ≤ 16 * budget B δ := by
  have h := c.six
  have w := budget_nonneg c.B_nonneg c.motion
  unfold budget at *
  linarith only [h, w, v, total_nonneg c.motion]

theorem split_slack (ht : 2 ≤ T) :
    1 / (T : ℝ) + 120 * T / denom T ≤ 1 / ((T / 2 : ℕ) : ℝ) ∧
    8 / (T : ℝ) + 16 / denom T ≤ 8 / ((T / 2 : ℕ) : ℝ) := by
  have p := paperParams ht
  have ht' : (2 : ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < T := by linarith
  have hu : (0 : ℝ) < ((T / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < T / 2 by omega)
  have htu : 2 * ((T / 2 : ℕ) : ℝ) ≤ T := by exact_mod_cast (show 2 * (T / 2) ≤ T by omega)
  have hD := p.posD
  have d : 120 * (T : ℝ) * T ≤ denom T := by
    have pow := pow_le_pow_right₀ (show (1 : ℝ) ≤ T by linarith) (show 2 ≤ 4 by decide)
    unfold denom
    linarith only [pow, sq_nonneg (T : ℝ)]
  have a : 120 * (T : ℝ) / denom T ≤ 1 / T := by
    rw [div_le_div_iff₀ hD ht0]
    linarith
  have b : 16 / denom T ≤ 8 / (T : ℝ) := by
    rw [div_le_div_iff₀ hD ht0]
    linarith [p.room]
  have gap : 2 / (T : ℝ) ≤ 1 / ((T / 2 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ ht0 hu]
    linarith
  constructor
  · rw [show (2 : ℝ) / T = 1 / T + 1 / T by ring] at gap
    exact (add_le_add le_rfl a).trans gap
  · calc
      _ ≤ 8 / (T : ℝ) + 8 / (T : ℝ) := add_le_add le_rfl b
      _ = 8 * (2 / (T : ℝ)) := by ring
      _ ≤ 8 * (1 / ((T / 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left gap (by norm_num)
      _ = _ := by ring

theorem Control.next (c : Control T B δ L A) (ht : 2 ≤ T)
    (out : Round T (denom T) ((denom T)^4) B dist R L X) :
    Control (T / 2) B δ X (accrue A (denom T) R) := by
  have hd := (paperParams ht).posD
  have w := budget_nonneg c.B_nonneg c.motion
  have h := split_slack ht
  refine ⟨by omega, c.B_nonneg, c.motion, fun t i => (c.dominates t i).trans
    ((out.step t).dominates i), fun t i => add_nonneg (c.accrued t i)
      (mul_nonneg (by positivity) (abs_nonneg _)), ?_, ?_⟩
  · have extra := mul_le_mul_of_nonneg_left c.six
      (show 0 ≤ 20 * (T : ℝ) / denom T by positivity)
    have slack := mul_le_mul_of_nonneg_right h.1 w
    have gr := out.growth
    simp only [div_eq_mul_inv] at extra slack gr ⊢
    have sz := c.size
    simp only [div_eq_mul_inv] at sz
    linarith only [extra, slack, gr, sz]
  · rw [accrue_total]
    have extra := mul_le_mul_of_nonneg_left (c.sixteen out.var)
      (show 0 ≤ 1 / denom T by positivity)
    have slack := mul_le_mul_of_nonneg_right h.2 w
    have sz := c.weighted
    simp only [div_eq_mul_inv] at extra slack sz ⊢
    linarith only [extra, slack, sz]

/-- Section "One grid for all earlier rounds", including all 3B tails. -/
theorem Control.grid (c : Control T B δ L A) (ht : 2 ≤ T)
    (out : Round T (denom T) ((denom T)^4) B dist R L X) :
    withTails B (adjusted X (accrue A (denom T) R) R) ≤ 32 * budget B δ := by
  have nxt := c.next ht out
  have hu : (1 : ℝ) ≤ ((T / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ T / 2 by omega)
  have wt : total (accrue A (denom T) R) ≤ 8 * budget B δ :=
    nxt.weighted.trans (mul_le_mul_of_nonneg_right (by
      simpa using div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 8 by norm_num) zero_lt_one hu)
      (budget_nonneg c.B_nonneg c.motion))
  have tail := nxt.tails
  unfold withTails at tail ⊢
  rw [adjusted_total]
  linarith only [tail, wt, c.sixteen out.var]

#print axioms initialControl
#print axioms Control.next
#print axioms Control.grid
end Control


section Rank
/-- Finite minimization over injections + one admissible time per row.
The two extra values are the old radius and the cap. -/
theorem finiteRank {τ : Type} [Fintype τ] {U : ℕ} (hu : 0 < U)
    (a b : ℝ) (legal : ι → τ → Prop) (score : ι → τ → ℝ) :
    ∃ v, ∀ z, v ≤ z ↔ Check.AtMost U a b z (fun w i u => legal i u ∧ score i u ≤ w) := by
  classical
  let F := Fin U → ι × τ
  let good (f : F) := Function.Injective (fun k => (f k).1) ∧ ∀ k, legal (f k).1 (f k).2
  have ne : (univ : Finset (Fin U)).Nonempty := ⟨⟨0, hu⟩, mem_univ _⟩
  let price (f : F) := univ.sup' ne (fun k => score (f k).1 (f k).2)
  let vals := insert a (insert b ((univ.filter good).image price))
  have ma : a ∈ vals := mem_insert_self _ _
  have mb : b ∈ vals := mem_insert_of_mem (mem_insert_self _ _)
  have nv : vals.Nonempty := ⟨a, ma⟩
  refine ⟨vals.min' nv, fun z => ⟨?_, ?_⟩⟩
  · intro le
    have mv := vals.min'_mem nv
    rcases mem_insert.mp mv with h|h
    · exact Or.inl (h ▸ le)
    rcases mem_insert.mp h with h|h
    · exact Or.inr (Or.inl (h ▸ le))
    obtain ⟨f, hf, eq⟩ := mem_image.mp h
    obtain ⟨inj, ok⟩ := (mem_filter.mp hf).2
    have each := (sup'_le_iff ne (fun k => score (f k).1 (f k).2)).mp (eq.trans_le le)
    exact Or.inr (Or.inr ⟨fun k => (f k).1, fun _ _ h => inj h,
      fun k => ⟨(f k).2, ok k, each k (mem_univ k)⟩⟩)
  · rintro (ha|hb|⟨f,inj,hf⟩)
    · exact (min'_le _ _ ma).trans ha
    · exact (min'_le _ _ mb).trans hb
    obtain ⟨u, hu'⟩ := Classical.axiomOfChoice hf
    let g : F := fun k => (f k, u k)
    have hg : good g := ⟨fun {_ _} h => inj _ _ h, fun k => (hu' k).1⟩
    have mem : price g ∈ vals := mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem price (mem_filter.mpr ⟨mem_univ _, hg⟩)))
    exact (min'_le _ _ mem).trans ((sup'_le_iff ne _).mpr fun k _ => (hu' k).2)

variable {n : ℕ}

/-- Length of [t,u) on one row, expressed using full times. -/
def span (X : Fin n → ι → ℝ) (t u : Fin (n+1)) (i : ι) :=
  ∑ k : Fin n, if t ≤ k.castSucc ∧ k.castSucc < u then X k i else 0

omit [Fintype ι] in
theorem span_self (X : Fin n → ι → ℝ) (t : Fin (n+1)) (i : ι) : span X t t i = 0 := by
  exact sum_eq_zero fun k _ => ite_eq_right (fun h => (not_lt_of_ge h.1) h.2)

omit [Fintype ι] in
theorem span_left (X : Fin n → ι → ℝ) (t : Fin n) {u : Fin (n+1)}
    (hu : t.succ ≤ u) (i : ι) :
    span X t.castSucc u i = span X t.succ u i + X t i := by
  have eq (k : Fin n) :
      (if t.castSucc ≤ k.castSucc ∧ k.castSucc < u then X k i else 0) =
      (if t.succ ≤ k.castSucc ∧ k.castSucc < u then X k i else 0) +
      (if k = t then X k i else 0) := by
    have tu : t.castSucc < u := lt_of_lt_of_le Fin.castSucc_lt_succ hu
    split_ifs <;> simp_all <;> omega
  unfold span
  simp_rw [eq]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]

omit [Fintype ι] in
theorem span_mono {L X : Fin n → ι → ℝ} (h : ∀ t i, L t i ≤ X t i)
    (t u : Fin (n+1)) (i : ι) : span L t u i ≤ span X t u i := by
  apply sum_le_sum
  intro k _
  split
  · exact h k i
  · exact le_rfl

abbrev Distance (n : ℕ) (ι : Type) := Fin (n+1) → Fin (n+1) → ι → ι → ℝ
def diagonal (d : Distance n ι) (t : Fin (n+1)) := d t t

/-- Projected distance d(t,u,i,j) is only used for t ≤ u. -/
structure Motion (B : ℝ) (δ : Fin n → ι → ℝ) (d : Distance n ι) : Prop where
  base : 0 ≤ B
  nonneg : ∀ t i, 0 ≤ δ t i
  dist : ∀ t u, t ≤ u → ∀ i j, 0 ≤ d t u i j
  symm : ∀ t i j, d t t i j = d t t j i
  tri : ∀ t i j h, d t t i j ≤ d t t i h + d t t j h
  horizontal : ∀ t u, t ≤ u → ∀ i j h, d t u i h ≤ d t u j h + d t t i j
  backward : ∀ (t : Fin n) u, t.succ ≤ u → ∀ i j,
    d t.castSucc u i j ≤ d t.succ u i j + 3 * δ t i
  forward : ∀ t u, t ≤ u → ∀ i j,
    d t t i j ≤ d t u i j + span (fun k l => 3 * δ k l) t u j

/-- One test uses the radius *before* the round and lengths *after* it. -/
structure Test (n : ℕ) (ι : Type) where
  T : ℕ
  R : Fin (n+1) → ι → ℝ
  X : Fin n → ι → ℝ

def Test.den (k : Test n ι) := denom k.T
def Test.capK (k : Test n ι) := k.den^4

def Test.passes (k : Test n ι) (d : Distance n ι) (t u : Fin (n+1)) (i j : ι) (z : ℝ) :=
  Check.Pass k.den k.capK (k.R t i) (k.R u j) (d t u i j) (span k.X t u j) z

def Test.value (k : Test n ι) (t u : Fin (n+1)) (i j : ι) :=
  max (max (max (k.R t i - k.R u j) 0) (max (k.R u j - k.R t i) 0 / k.den))
    (min (span k.X t u j / k.den) (k.R t i / k.capK))

def score (d : Distance n ι) (t u : Fin (n+1)) (i j : ι) : List (Test n ι) → ℝ
  | [] => max 0 (d t u i j)
  | k :: l => max (k.value t u i j) (score d t u i j l)

def accepted (d : Distance n ι) (H : List (Test n ι)) (t : Fin (n+1)) (i : ι)
    (z : ℝ) (j : ι) (u : Fin (n+1)) :=
  t ≤ u ∧ 0 ≤ z ∧ d t u i j ≤ z ∧ ∀ k ∈ H, k.passes d t u i j z

variable {δ L A : Fin n → ι → ℝ} {R : Fin (n+1) → ι → ℝ} {d : Distance n ι}
  {H : List (Test n ι)}

omit [Fintype ι] in
theorem value_iff (k : Test n ι) (p : Params k.T k.den k.capK)
    (t u : Fin (n+1)) (i j : ι) {z : ℝ} (hz : 0 ≤ z) (hd : d t u i j ≤ z) :
    k.value t u i j ≤ z ↔ k.passes d t u i j z := by
  have hk : 0 < k.capK := by linarith [p.posK]
  have hdz : 0 ≤ k.den * z := mul_nonneg p.posD.le hz
  unfold Test.value Test.passes
  simp only [max_le_iff, min_le_iff, div_le_iff₀ p.posD, div_le_iff₀ hk,
    mul_comm z k.den, mul_comm z k.capK]
  constructor
  · rintro ⟨⟨⟨lo,_⟩,⟨hi,_⟩⟩, lag⟩
    exact ⟨hz, hd, lo, hi, lag⟩
  · intro h
    exact ⟨⟨⟨h.lowers, hz⟩,⟨h.raises, hdz⟩⟩, h.lag⟩

omit [Fintype ι] in
theorem score_iff (ps : ∀ k ∈ H, Params k.T k.den k.capK)
    (t u : Fin (n+1)) (i j : ι) (z : ℝ) :
    score d t u i j H ≤ z ↔ 0 ≤ z ∧ d t u i j ≤ z ∧ ∀ k ∈ H, k.passes d t u i j z := by
  induction H with
  | nil => simp [score]
  | cons k l ih =>
    rw [List.forall_mem_cons] at ps
    rw [score, max_le_iff, ih ps.2, List.forall_mem_cons]
    constructor
    · rintro ⟨val,hz,hd,rest⟩
      exact ⟨hz,hd,(value_iff k ps.1 t u i j hz hd).mp val,rest⟩
    · rintro ⟨hz,hd,pass,rest⟩
      exact ⟨(value_iff k ps.1 t u i j hz hd).mpr pass,hz,hd,rest⟩

#print axioms finiteRank
#print axioms score_iff
end Rank


section Invariants
variable {n U : ℕ} {δ L A X : Fin n → ι → ℝ}
  {R S : Fin (n+1) → ι → ℝ} {d : Distance n ι}
  {H : List (Test n ι)} {k : Test n ι}

structure Invariant (T : ℕ) (B : ℝ) (d : Distance n ι)
    (R : Fin (n+1) → ι → ℝ) (L : Fin n → ι → ℝ) : Prop where
  nonneg : ∀ t i, 0 ≤ R t i
  cap : ∀ t i, R t i ≤ 4*B
  horizontal : ∀ t i j, R t i - R t j ≤ d t t i j
  drop : ∀ (t : Fin n) i, R t.castSucc i - R t.succ i ≤ L t i
  population : ∀ t i, (ball (d t t) (R t) i).card < T

/-- The old invariant supplies every hypothesis of solveRound. -/
theorem Invariant.input (inv : Invariant T B d R L) (m : Motion B δ d)
    (c : Control T B δ L A) : Input T B (diagonal d) R L :=
  ⟨m.base, c.nonneg, inv.nonneg 0, inv.cap _, inv.drop,
    fun t => ⟨m.dist _ _ le_rfl, m.tri _, inv.population t.succ⟩⟩

/-- Keep the preceding length table existentially so each persistent
test can invoke the proved one-step estimate from its own round. -/
structure Valid (δ X : Fin n → ι → ℝ) (d : Distance n ι) (k : Test n ι) : Prop where
  params : Params k.T k.den k.capK
  horizontal : ∀ t i j, k.R t i - k.R t j ≤ d t t i j
  below : ∀ t i, k.X t i ≤ X t i
  own : ∃ prev : Fin n → ι → ℝ, (∀ t i, 3 * δ t i ≤ prev t i) ∧
    ∀ t : Fin n, Step k.T k.den k.capK (d t.succ t.succ) (k.R t.castSucc)
      (k.R t.succ) (prev t) (k.X t)

omit [Fintype ι] in
theorem Params.ge_one (p : Params T D K) : 1 ≤ D := by linarith [p.room, p.one]

theorem Valid.present (v : Valid δ X d k) (m : Motion B δ d)
    (t : Fin (n+1)) (i j : ι) {z : ℝ} (le : d t t i j ≤ z) :
    k.passes d t t i j z := by
  have hk := v.params.posK
  have h₀ := m.dist t t le_rfl i j
  have h₁ := v.horizontal t i j
  have h₂ := v.horizontal t j i
  have hsym : d t t j i ≤ d t t i j := (m.symm t j i).le
  unfold Test.passes
  rw [span_self]
  exact Check.monotoneScore v.params.posD.le (by linarith) le
    (Check.atPresent v.params.ge_one (by linarith) h₀ h₁ (h₂.trans hsym))

theorem Valid.shift (v : Valid δ X d k) (m : Motion B δ d)
    {t u : Fin (n+1)} {i j h : ι} {z : ℝ} (htu : t ≤ u)
    (hpass : k.passes d t u j h z) :
    k.passes d t u i h (z + d t t i j) := by
  exact Check.horizontal v.params.ge_one (by linarith [v.params.posK])
    (m.dist t t le_rfl i j) (m.horizontal t u htu i j h)
    (by linarith only [v.horizontal t i j])
    (by linarith only [v.horizontal t j i, m.symm t i j]) hpass

theorem Valid.retreat (v : Valid δ X d k) (m : Motion B δ d)
    {t : Fin n} {u : Fin (n+1)} {i j : ι} {z : ℝ} (htu : t.succ ≤ u)
    (hpass : k.passes d t.succ u i j z) :
    k.passes d t.castSucc u i j (z + X t i) := by
  obtain ⟨prev, dom, st⟩ := v.own
  have cost := (m.backward t u htu i j).trans (add_le_add le_rfl (dom t i))
  have tri := (m.forward t.succ u htu i j).trans (add_le_add le_rfl
    (span_mono (L := fun t i => 3 * δ t i) (X := k.X)
      (fun a b => (dom a b).trans ((st a).dominates b)) _ _ j))
  unfold Test.passes
  rw [span_left _ _ htu]
  exact Check.monotoneScore v.params.posD.le (by linarith [v.params.posK])
    (add_le_add le_rfl (v.below t i)) ((st t).backwards v.params i j cost tri hpass)

/-- Exact graph of the capped, nested order statistic for all thresholds z. -/
def Cut (U : ℕ) (B : ℝ) (d : Distance n ι) (H : List (Test n ι))
    (R S : Fin (n+1) → ι → ℝ) :=
  ∀ t i z, S t i ≤ z ↔ Check.AtMost U (R t i) (4*B) z (accepted d H t i)

theorem makeCut (hu : 0 < U) (B : ℝ) (R : Fin (n+1) → ι → ℝ)
    (valid : ∀ k ∈ H, Valid δ X d k) : ∃ S, Cut U B d H R S := by
  have one (t i) : ∃ v, ∀ z, v ≤ z ↔ Check.AtMost U (R t i) (4*B) z (accepted d H t i) := by
    obtain ⟨v, hv⟩ := finiteRank hu (R t i) (4*B) (fun (_ : ι) u => t ≤ u)
      (fun j u => score d t u i j H)
    refine ⟨v, fun z => ?_⟩
    have eq : (fun w j u => t ≤ u ∧ score d t u i j H ≤ w) = accepted d H t i := by
      funext w j u
      unfold accepted
      rw [score_iff (fun k hk => (valid k hk).params)]
    rw [← eq]
    exact hv z
  exact Classical.axiomOfChoice fun t => Classical.axiomOfChoice (one t)

omit [Fintype ι] in
theorem Cut.nested (cut : Cut U B d H R S) (t i) : S t i ≤ R t i :=
  (cut t i _).mpr (Or.inl le_rfl)

omit [Fintype ι] in
theorem Cut.raw (cut : Cut U B d H R S) (t i) (h : S t i < R t i) (hc : R t i ≤ 4*B) :
    Check.Enough U (accepted d H t i (S t i)) :=
  Check.rawWitnesses h (h.trans_le hc) ((cut t i _).mp le_rfl)

theorem Cut.population (cut : Cut U B d H R S) (m : Motion B δ d)
    (valid : ∀ k ∈ H, Valid δ X d k) (hu : 0 < U) (t i) :
    (ball (d t t) (S t) i).card < U := by
  let C := ball (d t t) (S t) i
  by_contra! h
  have hC : U ≤ C.card := h
  have ne : C.Nonempty := card_pos.mp (lt_of_lt_of_le hu hC)
  obtain ⟨j, hj, maxj⟩ := exists_max_image C (d t t i) ne
  have small : d t t i j < S t i := (mem_filter.mp hj).2
  apply small.not_ge
  apply (cut t i _).mpr
  right; right
  let f : Fin U ↪ C := (Fin.castLEEmb hC).trans C.equivFin.symm.toEmbedding
  refine ⟨fun a => (f a).val, fun _ _ e => f.injective (Subtype.ext e), ?_⟩
  intro a
  have le := maxj _ (f a).property
  exact ⟨t, le_rfl, m.dist t t le_rfl i j, le,
    fun k hk => (valid k hk).present m _ _ _ le⟩

theorem Cut.invariant (cut : Cut U B d H R S) (m : Motion B δ d)
    (hu : 0 < U) (inv : Invariant T B d R L) (valid : ∀ k ∈ H, Valid δ X d k)
    (dom : ∀ t i, L t i ≤ X t i) (ctl : Control U B δ X A) :
    Invariant U B d S X := by
  refine ⟨?_, fun t i => (cut.nested t i).trans (inv.cap t i), ?_, ?_,
    cut.population m valid hu⟩
  · intro t i
    rcases (cut t i _).mp le_rfl with h|h|⟨f,_,hf⟩
    · exact (inv.nonneg t i).trans h
    · linarith only [h, m.base]
    · obtain ⟨_,_,hz,_⟩ := hf ⟨0,hu⟩
      exact hz
  · intro t i j
    rw [sub_le_iff_le_add', cut]
    refine Check.preserveRank (m.dist t t le_rfl i j)
      (by linarith only [inv.horizontal t i j]) ?_ ((cut t j _).mp le_rfl)
    rintro h u ⟨hu,hz,hd,hk⟩
    exact ⟨hu, add_nonneg hz (m.dist t t le_rfl _ _),
      (m.horizontal t u hu i j h).trans (add_le_add hd le_rfl),
      fun k mem => (valid k mem).shift m hu (hk k mem)⟩
  · intro t i
    rw [sub_le_iff_le_add', cut]
    refine Check.preserveRank (ctl.nonneg t i)
      (by linarith only [inv.drop t i, dom t i]) ?_ ((cut t.succ i _).mp le_rfl)
    rintro j u ⟨hu,hz,hd,hk⟩
    exact ⟨le_trans Fin.castSucc_lt_succ.le hu, add_nonneg hz (ctl.nonneg t i),
      (m.backward t u hu i j).trans (add_le_add hd (ctl.dominates t i)),
      fun k mem => (valid k mem).retreat m hu (hk k mem)⟩

#print axioms makeCut
#print axioms Cut.raw
#print axioms Cut.invariant
end Invariants


section Iteration
variable {n : ℕ} {δ L X : Fin n → ι → ℝ} {d : Distance n ι}
  {R S : Fin (n+1) → ι → ℝ} {H : List (Test n ι)}

/-- Tests are stored newest first. The previous list remains available
verbatim for persistent comparisons. -/
def weighted : List (Test n ι) → Fin n → ι → ℝ
  | [] => 0
  | k :: H => accrue (weighted H) k.den k.R

omit [Fintype ι] in
theorem weighted_eq (H : List (Test n ι)) (t i) :
    weighted H t i = (H.map (fun k => (1 / k.den) * |change k.R t i|)).sum := by
  induction H with
  | nil => simp [weighted]
  | cons k l ih => simp [weighted, accrue, ih, add_comm]

/-- A trace records only the defining equations and the prescribed order
statistics. No bounds, invariants, or existence hypotheses are built in. -/
inductive Run (B : ℝ) (δ : Fin n → ι → ℝ) (d : Distance n ι) :
    ℕ → (Fin (n+1) → ι → ℝ) → (Fin n → ι → ℝ) → List (Test n ι) → Prop
  | start : Run B δ d (Fintype.card ι + 1) (fun _ _ => 4*B) (fun t i => 3*δ t i) []
  | next {T : ℕ} {R S : Fin (n+1) → ι → ℝ} {L X : Fin n → ι → ℝ}
      {H : List (Test n ι)} (prev : Run B δ d T R L H) (ht : 2 ≤ T)
      (eq : ∀ t : Fin n, Equation (denom T) ((denom T)^4) (d t.succ t.succ)
        (R t.castSucc) (R t.succ) (L t) (X t))
      (cut : Cut (T / 2) B d (⟨T,R,X⟩ :: H) R S) :
      Run B δ d (T / 2) S X (⟨T,R,X⟩ :: H)

structure State (T : ℕ) (B : ℝ) (δ : Fin n → ι → ℝ) (d : Distance n ι)
    (R : Fin (n+1) → ι → ℝ) (L : Fin n → ι → ℝ) (H : List (Test n ι)) : Prop where
  control : Control T B δ L (weighted H)
  inv : Invariant T B d R L
  valid : ∀ k ∈ H, Valid δ L d k

theorem startState (m : Motion B δ d) :
    State (Fintype.card ι + 1) B δ d (fun _ _ => 4*B) (fun t i => 3*δ t i) [] := by
  refine ⟨initialControl m.base m.nonneg, ⟨?_, fun _ _ => le_rfl, ?_, ?_, ?_⟩, by simp⟩
  · exact fun _ _ => mul_nonneg (by norm_num) m.base
  · intro t i j
    rw [sub_self]
    exact m.dist t t le_rfl i j
  · intro t i
    rw [sub_self]
    exact mul_nonneg (by norm_num) (m.nonneg t i)
  · exact fun _ _ => Nat.lt_succ_of_le (card_le_univ _)

theorem State.extend (s : State T B δ d R L H) (ht : 2 ≤ T)
    (out : Round T (denom T) ((denom T)^4) B (diagonal d) R L X) :
    ∀ k ∈ (⟨T,R,X⟩ :: H : List (Test n ι)), Valid δ X d k := by
  rw [List.forall_mem_cons]
  refine ⟨⟨paperParams ht, s.inv.horizontal, fun _ _ => le_rfl,
    L, s.control.dominates, out.step⟩, ?_⟩
  intro k hk
  have prior := s.valid k hk
  exact ⟨prior.params, prior.horizontal,
    fun t i => (prior.below t i).trans ((out.step t).dominates i), prior.own⟩

theorem State.advance (s : State T B δ d R L H) (m : Motion B δ d) (ht : 2 ≤ T)
    (out : Round T (denom T) ((denom T)^4) B (diagonal d) R L X)
    (cut : Cut (T / 2) B d (⟨T,R,X⟩ :: H) R S) :
    State (T / 2) B δ d S X (⟨T,R,X⟩ :: H) := by
  have c := s.control.next ht out
  have v := s.extend ht out
  exact ⟨c, cut.invariant m c.positive s.inv v (fun t => (out.step t).dominates) c, v⟩

/-- Even a bare solution of the equations must agree with the constructed
one. In particular negative or over-budget alternative solutions cannot occur. -/
theorem State.recover (s : State T B δ d R L H) (m : Motion B δ d) (ht : 2 ≤ T)
    (eq : ∀ t : Fin n, Equation (denom T) ((denom T)^4) (d t.succ t.succ)
      (R t.castSucc) (R t.succ) (L t) (X t)) :
    Round T (denom T) ((denom T)^4) B (diagonal d) R L X := by
  obtain ⟨Y, out⟩ := solveRound (paperParams ht) (s.inv.input m s.control)
  have he : X = Y := funext fun t => (out.step t).unique _ (eq t)
  exact he.symm ▸ out

theorem Run.state (run : Run B δ d T R L H) (m : Motion B δ d) :
    State T B δ d R L H := by
  induction run with
  | start => exact startState m
  | next _ ht eq cut ih => exact ih.advance m ht (ih.recover m ht eq) cut

/-- The construction in one round has no inputs about the new table. -/
theorem Run.advance (run : Run B δ d T R L H) (m : Motion B δ d) (ht : 2 ≤ T) :
    ∃ S X, Run B δ d (T / 2) S X (⟨T,R,X⟩ :: H) := by
  have s := run.state m
  obtain ⟨X, out⟩ := solveRound (paperParams ht) (s.inv.input m s.control)
  obtain ⟨S, cut⟩ := makeCut (show 0 < T / 2 by omega) B R (s.extend ht out)
  exact ⟨S, X, run.next ht (fun t => (out.step t).equation) cut⟩

/-- A complete trace reaches the terminal population parameter, with the
entire previous trace retained as a suffix of the list. -/
theorem Run.finish (run : Run B δ d T R L H) (m : Motion B δ d) :
    ∃ S X extra, Run B δ d 1 S X (extra ++ H) := by
  induction T using Nat.strong_induction_on generalizing R L H with
  | h T ih =>
    have ht := (run.state m).control.positive
    by_cases h : 2 ≤ T
    · obtain ⟨S,X,nxt⟩ := run.advance m h
      obtain ⟨Z,Y,tail,done⟩ := ih (T / 2) (Nat.div_lt_self ht (by decide)) nxt
      exact ⟨Z,Y,tail ++ [⟨T,R,X⟩], by simpa [List.append_assoc] using done⟩
    · have eq : T = 1 := by omega
      subst T
      exact ⟨R,L,[],run⟩

/-- Each head of the trace exposes the corresponding exact round,
its persistent threshold, and all length and variation estimates. -/
theorem Run.peel {k : Test n ι} (run : Run B δ d T S X (k :: H)) (m : Motion B δ d) :
    T = k.T / 2 ∧ X = k.X ∧ 2 ≤ k.T ∧
    Cut T B d (k :: H) k.R S ∧
    (∃ prev, Run B δ d k.T k.R prev H ∧
      Round k.T k.den k.capK B (diagonal d) k.R prev k.X) ∧
    budget B X ≤ 6 * budget B δ ∧ withTails B X ≤ 8 * budget B δ ∧
    variation k.R ≤ 16 * budget B δ ∧
    withTails B (adjusted X (weighted (k :: H)) k.R) ≤ 32 * budget B δ := by
  cases run with
  | next prev ht eq cut =>
    have s := prev.state m
    have out := s.recover m ht eq
    have c := s.control.next ht out
    exact ⟨rfl, rfl, ht, cut, ⟨_,prev,out⟩, c.six, c.tails,
      s.control.sixteen out.var, s.control.grid ht out⟩

theorem Run.each (run : Run B δ d T R L H) (m : Motion B δ d) :
    ∀ k ∈ H, withTails B k.X ≤ 8 * budget B δ ∧ variation k.R ≤ 16 * budget B δ ∧
      ∃ prior S, Run B δ d (k.T / 2) S k.X (k :: prior) ∧
        withTails B (adjusted k.X (weighted (k :: prior)) k.R) ≤ 32 * budget B δ := by
  induction run with
  | start => simp
  | next prev ht eq cut ih =>
    have nxt := prev.next ht eq cut
    obtain ⟨_,_,_,_,_,_,tail,v,grid⟩ := nxt.peel m
    rw [List.forall_mem_cons]
    exact ⟨⟨tail,v,_,_,nxt,grid⟩,ih⟩

/-- From projected distances and motions only, construct the entire
sequence, starting at m+1 and stopping at 1. -/
theorem construct (m : Motion B δ d) :
    ∃ R L H, Run B δ d 1 R L H ∧ Invariant 1 B d R L ∧
      (∀ t i, 3 * δ t i ≤ L t i) ∧ budget B L ≤ 6 * budget B δ ∧
      withTails B L ≤ 8 * budget B δ ∧ variation R ≤ 16 * budget B δ ∧
      ∀ k ∈ H, withTails B k.X ≤ 8 * budget B δ ∧ variation k.R ≤ 16 * budget B δ ∧
        ∃ prior S, Run B δ d (k.T / 2) S k.X (k :: prior) ∧
          withTails B (adjusted k.X (weighted (k :: prior)) k.R) ≤ 32 * budget B δ := by
  obtain ⟨R,L,H,done⟩ := (Run.start (B := B) (δ := δ) (d := d)).finish m
  rw [List.append_nil] at done
  have s := done.state m
  have c := s.control
  have v := variation_budget (s.inv.nonneg 0) (s.inv.cap _) c.nonneg s.inv.drop
  exact ⟨R,L,H,done,s.inv,c.dominates,c.six,c.tails,c.sixteen v.2,done.each m⟩

#print axioms Run.state
#print axioms Run.advance
#print axioms Run.peel
#print axioms construct
end Iteration


section Prices
open MetricGeom
variable {n : ℕ} {M : ℝ}

/-- Each entry Z t i is a terminal extension of the signed price at t.
Extensions at different times need not agree. -/
def projected (Z : Fin (n+1) → ι → Ball n M) : Distance n ι :=
  fun t u i j => MetricGeom.D t.val (Z t i) (Z u j)

def motionCost (Z : Fin (n+1) → ι → Ball n M) (t : Fin n) (i : ι) :=
  N t.val (Z t.castSucc i) (Z t.succ i)

variable (Z : Fin (n+1) → ι → Ball n M)

omit [Fintype ι] in
theorem projected_self (t : Fin (n+1)) (i : ι) : projected Z t t i i = 0 :=
  rho_self _ _

omit [Fintype ι] in
theorem projected_tri (hM : 0 < M) (t : Fin (n+1)) (a b c : Ball n M) :
    MetricGeom.D t.val a c ≤ MetricGeom.D t.val a b + MetricGeom.D t.val b c :=
  rho_tri _ _ _ hM

omit [Fintype ι] in
theorem projected_backward (hM : 0 < M) (t : Fin n) (u : Fin (n+1)) (i j : ι) :
    projected Z t.castSucc u i j ≤ projected Z t.succ u i j + 3 * motionCost Z t i := by
  have tri := projected_tri hM t.castSucc (Z t.castSucc i) (Z t.succ i) (Z u j)
  have first := D_upper hM t.val (Z t.castSucc i) (Z t.succ i)
  have next := D_mono hM (Nat.le_succ t.val) (Z t.succ i) (Z u j)
  exact tri.trans ((add_le_add first next).trans_eq (add_comm _ _))

omit [Fintype ι] in
theorem projected_path (hM : 0 < M) (t u : Fin (n+1)) (htu : t ≤ u) (i : ι) :
    projected Z t u i i ≤ span (fun k l => 3 * motionCost Z k l) t u i := by
  induction t using Fin.reverseInduction with
  | last =>
    rw [Fin.last_le_iff.mp htu, span_self, projected_self]
  | cast k ih =>
    rcases htu.eq_or_lt with he|hl
    · rw [he, span_self, projected_self]
    · have hu : k.succ ≤ u := by
        rw [Fin.le_def, Fin.val_succ]
        exact hl
      rw [span_left _ _ hu]
      exact (projected_backward Z hM k u i i).trans (add_le_add (ih hu) le_rfl)

omit [Fintype ι] in
theorem priceMotion (hM : 0 < M) (hB : 0 ≤ B) :
    Motion B (motionCost Z) (projected Z) := by
  refine ⟨hB, fun _ _ => gap_nonneg _ _, fun _ _ _ _ _ => rho_nonneg _ _ hM,
    fun _ _ _ => rho_symm _ _ _, ?_, ?_, ?_, ?_⟩
  · intro t i j h
    exact (projected_tri hM t (Z t i) (Z t h) (Z t j)).trans
      (add_le_add le_rfl (rho_symm _ _ _).le)
  · intro t u _ i j h
    exact (projected_tri hM t (Z t i) (Z t j) (Z u h)).trans_eq (add_comm _ _)
  · exact fun t u _ i j => projected_backward Z hM t u i j
  · intro t u hu i j
    have sym : MetricGeom.D t.val (Z u j) (Z t j) = projected Z t u j j := rho_symm _ _ _
    exact (projected_tri hM t (Z t i) (Z u j) (Z t j)).trans
      (add_le_add le_rfl (sym.trans_le (projected_path Z hM t u hu j)))

/-- The final full-time radius is zero, since the strict ball would
otherwise include its own center. -/
theorem terminal_zero {R : Fin (n+1) → ι → ℝ} {L : Fin n → ι → ℝ}
    (inv : Invariant 1 B (projected Z) R L) : R = 0 := by
  funext t i
  apply le_antisymm _ (inv.nonneg t i)
  change R t i ≤ 0
  by_contra! h
  have mem : i ∈ ball (projected Z t t) (R t) i :=
    mem_filter.mpr ⟨mem_univ _, (projected_self Z t i).trans_lt h⟩
  exact (not_le_of_gt (inv.population t i)) (card_pos.mpr ⟨i, mem⟩)

/-- Raw time-dependent tree prices. Only the pointwise mass bound and
the signs of the two scales will be needed. -/
abbrev Prices (n : ℕ) (ι : Type) := (t : Fin (n+1)) → ι → Price t.val
variable (P : Prices n ι) (hp : ∀ t i, mass (P t i) ≤ M)

def liftPrices (P : Prices n ι) (hp : ∀ t i, mass (P t i) ≤ M) :
    Fin (n+1) → ι → Ball n M :=
  fun t i => terminal t.is_le (P t i) (hp t i)

def delta (P : Prices n ι) (t : Fin n) (i : ι) :=
  gap (P t.castSucc i) (project (Nat.le_succ t.val) (P t.succ i))

omit [Fintype ι] in
theorem projected_at (t u : Fin (n+1)) (h : t ≤ u) (i j : ι) :
    projected (liftPrices P hp) t u i j =
      rho M (P t i) (project (show t.val ≤ u.val from h) (P u j)) := by
  unfold projected liftPrices
  rw [D_at t.is_le]
  change rho M (project t.is_le (extend t.is_le (P t i)))
    (project t.is_le (extend u.is_le (P u j))) = _
  rw [project_extend, earlier_extend (show t.val ≤ u.val from h) u.is_le]

omit [Fintype ι] in
theorem delta_eq : motionCost (liftPrices P hp) = delta P := by
  funext t i
  unfold motionCost liftPrices delta
  rw [N_at (show t.val ≤ n from t.isLt.le)]
  change gap (project t.castSucc.is_le (extend t.castSucc.is_le (P t.castSucc i)))
    (project t.castSucc.is_le (extend t.succ.is_le (P t.succ i))) = _
  rw [project_extend, earlier_extend (Nat.le_succ t.val) t.succ.is_le]

omit [Fintype ι] in
theorem rawMotion (hM : 0 < M) (hB : 0 ≤ B) :
    Motion B (delta P) (projected (liftPrices P hp)) := by
  rw [← delta_eq P hp]
  exact priceMotion _ hM hB

/-- Main entry point from raw tree prices. Run.peel recovers the precise
(share) equations, strict list and persistent score witnesses at each round. -/
theorem constructPrices (hM : 0 < M) (hB : 0 ≤ B) :
    ∃ L H, Run B (delta P) (projected (liftPrices P hp)) 1 0 L H ∧
      (∀ t i, 3 * delta P t i ≤ L t i) ∧ budget B L ≤ 6 * budget B (delta P) ∧
      withTails B L ≤ 8 * budget B (delta P) ∧
      ∀ k ∈ H, withTails B k.X ≤ 8 * budget B (delta P) ∧
        variation k.R ≤ 16 * budget B (delta P) ∧
        ∃ prior S, Run B (delta P) (projected (liftPrices P hp)) (k.T / 2) S k.X (k :: prior) ∧
          withTails B (adjusted k.X (weighted (k :: prior)) k.R) ≤ 32 * budget B (delta P) := by
  obtain ⟨R,L,H,run,inv,dom,six,tail,_,each⟩ := construct (rawMotion P hp hM hB)
  rw [terminal_zero _ inv] at run
  exact ⟨L,H,run,dom,six,tail,each⟩

#print axioms delta_eq
#print axioms projected_at
#print axioms rawMotion
#print axioms constructPrices
end Prices

end RadiusGeom
