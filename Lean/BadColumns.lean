import Spec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 2, Lemma 4. Squared coefficient norms are used throughout. -/
noncomputable section
namespace BadColumns
open scoped Classical
open Matrix
set_option maxHeartbeats 1000000

def sigma : ℝ := 1/5120
def growth : ℝ := 1 + (sigma/8)^2

theorem bern (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1 + (n:ℝ) * x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith)
    nlinarith only [h,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

theorem block_growth : (2:ℝ) ≤ growth ^ (2^32 : ℕ) := by
  unfold growth sigma
  exact le_trans (by norm_num) (bern _ (sq_nonneg _) _)

theorem count {h r p : ℕ} (rp : r ≤ p) (empty : r = 0 → h = 0)
    (det : growth^(h-r) ≤ (2*(h:ℝ) / r)^r) :
    h ≤ 2^40 * p := by
  by_cases er : r = 0
  · simp [empty er]
  have hr : 0 < r := Nat.pos_of_ne_zero er
  by_contra! too
  have huge : 2^40 * r < h := lt_of_le_of_lt (Nat.mul_le_mul_left _ rp) too
  let B := 2^32 * r
  have bp : 0 < B := by unfold B; positivity
  let s := (h-r) / B - 40
  have low : 40 ≤ (h-r)/B := by
    rw [Nat.le_div_iff_mul_le bp]
    unfold B
    omega
  have se : s+40 = (h-r)/B := Nat.sub_add_cancel low
  have ub := Nat.lt_mul_div_succ (h-r) bp
  rw [← se] at ub
  change h-r < (2^32*r)*(s+41) at ub
  have hi : h < ((s+41)*2^32+1)*r := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,mul_comm (s+41)]
    omega
  have ratio : 2*(h:ℝ)/r < (2:ℝ)^(s+40) := by
    have rpos : (0:ℝ) < r := by exact_mod_cast hr
    rw [div_lt_iff₀ rpos, pow_add]
    have hs : (s:ℝ) + 1 ≤ (2:ℝ)^s := by
      exact_mod_cast (show s + 1 ≤ 2^s from Nat.lt_two_pow_self)
    have t : (h:ℝ) < (((s:ℝ)+41)*2^32+1)*r := by exact_mod_cast hi
    have u : (0:ℝ) ≤ s := Nat.cast_nonneg _
    have a : 2 * (((s:ℝ)+41)*2^32+1) ≤ 2^s * (2:ℝ)^40 := by linarith
    linarith only [t,mul_le_mul_of_nonneg_right a rpos.le]
  have e : 2^32 * ((s+40)*r) ≤ h-r := by
    rw [mul_left_comm, se]
    exact Nat.div_mul_le_self _ _
  have a := pow_lt_pow_left₀ ratio (by positivity) er
  apply (not_lt_of_ge det)
  refine a.trans_le ?_
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by norm_num) block_growth _).trans
    (by rw [← pow_mul]; exact pow_le_pow_right₀ (by unfold growth; linarith [sq_nonneg (sigma/8)]) e)


variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

def partialUpdate (a b : I → ℝ) (s : Finset I) : Matrix I I ℝ :=
  Matrix.of fun i j => (1 : Matrix I I ℝ) i j + if i ∈ s then a i * b j else 0

theorem rank_one (a b : I → ℝ) :
    (1 + vecMulVec a b).det = 1 + a ⬝ᵥ b := by
  let A := partialUpdate a b
  have main (s : Finset I) :
      (A s).det = 1 + ∑ i ∈ s, a i * b i ∧
      ∀ j ∉ s, ((A s).updateRow j b).det = b j := by
    induction s using Finset.induction_on with
    | empty =>
      have e : A ∅ = 1 := by ext; simp [A,partialUpdate]
      rw [e]
      refine ⟨by simp,?_⟩
      intro j _
      have eq : (∑ k, b k • (1 : Matrix I I ℝ) k) = b := by
        funext k
        simp [Finset.sum_apply,Matrix.one_apply,mul_ite]
      simpa only [eq,det_one,smul_eq_mul,mul_one] using
        det_updateRow_sum (1 : Matrix I I ℝ) j b
    | insert i s hi ih =>
      have e : A (insert i s) = (A s).updateRow i (A s i + a i • b) := by
        ext u v
        by_cases h : u = i
        · simp [A,partialUpdate,h,hi]
        · simp [A,partialUpdate,Matrix.updateRow_apply,h]
      rw [e]
      constructor
      · rw [det_updateRow_add,updateRow_eq_self,det_updateRow_smul,ih.1,ih.2 i hi,
          Finset.sum_insert hi]
        ring
      · intro j hj
        simp only [Finset.mem_insert,not_or] at hj
        have h := Ne.symm hj.1
        have z : (((A s).updateRow j b).updateRow i b).det = 0 := by
          simpa only [updateRow_self] using
            (det_updateRow_eq_zero (M := (A s).updateRow j b) hj.1)
        rw [updateRow_comm _ h,det_updateRow_add,det_updateRow_smul,z,mul_zero,add_zero]
        have t : ((A s).updateRow j b).updateRow i (A s i) = (A s).updateRow j b := by
          simpa only [updateRow_ne h] using updateRow_eq_self ((A s).updateRow j b) i
        rw [t,ih.2 j hj.2]
  have e : A Finset.univ = 1 + vecMulVec a b := by
    ext i j
    simp [A,partialUpdate,vecMulVec_apply]
  rw [← e]
  exact (main _).1

theorem solve (G : Matrix I I ℝ) (h : 0 < G.det) (v : I → ℝ) :
    G *ᵥ (G⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr h.ne'),one_mulVec]

theorem determinant_lemma (G : Matrix I I ℝ) (h : 0 < G.det) (v : I → ℝ) :
    (G + vecMulVec v v).det = G.det * (1 + (G⁻¹ *ᵥ v) ⬝ᵥ v) := by
  rw [← rank_one,← det_mul,mul_add,mul_one,mul_vecMulVec,solve G h]

def Bad (A : Matrix I T ℝ) (v : I → ℝ) (s : ℝ) : Prop :=
  ∀ x : T → ℝ, A *ᵥ x = v → s^2 < ∑ t, x t ^ 2

/-- Solving on the current row coordinates produces actual coefficients, so
badness alone forces growth. No separate minimum-norm premise is used. -/
theorem fixed_rank (A : Matrix I T ℝ) (v : I → ℝ)
    (pos : 0 < (A * Aᵀ).det) (bad : Bad A v (sigma/8)) :
    (A * Aᵀ).det * growth ≤ (A * Aᵀ + vecMulVec v v).det := by
  let z := (A * Aᵀ)⁻¹ *ᵥ v
  have rep : A *ᵥ (Aᵀ *ᵥ z) = v := by rw [mulVec_mulVec]; exact solve _ pos v
  have energy : z ⬝ᵥ v = ∑ t, (Aᵀ *ᵥ z) t ^ 2 := by
    calc
      _ = z ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ z)) := by rw [rep]
      _ = _ := by rw [dotProduct_mulVec,← mulVec_transpose]; simp only [dotProduct,pow_two]
  rw [determinant_lemma _ pos]
  apply mul_le_mul_of_nonneg_left _ pos.le
  unfold growth
  exact add_le_add le_rfl ((bad _ rep).le.trans_eq energy.symm)

#print axioms fixed_rank
#print axioms count


variable [LinearOrder T]

def restrictCols (A : Matrix I T ℝ) (S : Finset T) : Matrix I T ℝ :=
  Matrix.of fun i t => if t ∈ S then A i t else 0

def gram (A : Matrix I T ℝ) (S : Finset T) :=
  restrictCols A S * (restrictCols A S)ᵀ

omit [Fintype I] [DecidableEq I] in
theorem gram_entry (A : Matrix I T ℝ) (S : Finset T) (i j : I) :
    gram A S i j = ∑ t ∈ S, A i t * A j t := by
  simp only [gram,Matrix.mul_apply,Matrix.transpose_apply,restrictCols,Matrix.of_apply]
  rw [← Finset.sum_filter_of_ne (p := fun t => t ∈ S) (by
    intro t _ h
    by_contra hn
    simp [hn] at h)]
  simp

omit [Fintype I] [DecidableEq I] in
theorem gram_insert (A : Matrix I T ℝ) (S : Finset T) (t : T) (h : t ∉ S) :
    gram A (insert t S) = gram A S + vecMulVec (A.col t) (A.col t) := by
  ext i j
  rw [gram_entry,Finset.sum_insert h,Matrix.add_apply,gram_entry,vecMulVec_apply,add_comm]
  rfl

/-- The reverse greedy pivots are exactly those columns for which a dependence
with vanishing earlier coefficients must have zero coefficient here. -/
def pivots (A : Matrix I T ℝ) : Finset T := Finset.univ.filter fun t =>
  ∀ z : T → ℝ, A *ᵥ z = 0 → (∀ j, j < t → z j = 0) → z t = 0

def LaterBad (A : Matrix I T ℝ) (s : ℝ) : Prop :=
  ∀ t : T, ∀ x : T → ℝ, (∀ j, j ≤ t → x j = 0) → A *ᵥ x = A.col t →
    s^2 < ∑ j, x j^2

omit [Fintype I] [DecidableEq I] in
/-- Keeping the whole pivot basis present costs nothing. Every earlier pivot
coefficient in any representation of a nonpivot by this augmented set vanishes. -/
theorem protect (A : Matrix I T ℝ) (t : T) (ht : t ∉ pivots A)
    (x : T → ℝ) (rep : A *ᵥ x = A.col t)
    (allow : ∀ j, j ≤ t → j ∉ pivots A → x j = 0) :
    ∀ j, j ≤ t → x j = 0 := by
  let S := Finset.univ.filter (fun j => j ≤ t ∧ x j ≠ 0)
  intro j hj
  by_contra hx
  have ne : S.Nonempty := ⟨j,by simp [S,hj,hx]⟩
  let k := S.min' ne
  have hk : k ≤ t ∧ x k ≠ 0 := (Finset.mem_filter.mp (S.min'_mem ne)).2
  have kp : k ∈ pivots A := by
    by_contra hn
    exact hk.2 (allow k hk.1 hn)
  have lt : k < t := lt_of_le_of_ne hk.1 (fun e => ht (e ▸ kp))
  have rel : A *ᵥ (x - Pi.single t 1) = 0 := by
    rw [mulVec_sub,rep,mulVec_single_one,sub_self]
  have h := (Finset.mem_filter.mp kp).2 _ rel (by
    intro u hu
    have e : x u = 0 := by
      by_contra hn
      exact (not_le_of_gt hu) (S.min'_le u (by simp [S,(hu.trans lt).le,hn]))
    simp [e,Pi.single_eq_of_ne (hu.trans lt).ne])
  exact hk.2 (by simpa [Pi.single_eq_of_ne lt.ne] using h)

omit [Fintype I] [DecidableEq I] in
theorem augmented (A : Matrix I T ℝ) (s : ℝ) (bad : LaterBad A s)
    (t : T) (ht : t ∉ pivots A) (S : Finset T) (future : ∀ j ∈ S, t < j) :
    Bad (restrictCols A (pivots A ∪ S)) (A.col t) s := by
  intro x rep
  let y := fun j => if j ∈ pivots A ∪ S then x j else 0
  have ry : A *ᵥ y = A.col t := by
    rw [← rep]
    funext i
    apply Finset.sum_congr rfl
    intro j _
    simp [restrictCols,y,ite_mul,mul_ite]
  have l := protect A t ht y ry (by
    intro j hj hn
    have h : j ∉ S := fun h => (not_lt_of_ge hj) (future j h)
    simp [y,hn,h])
  refine (bad t y l ry).trans_le (Finset.sum_le_sum ?_)
  intro j _
  unfold y
  split
  · exact le_rfl
  · simpa using sq_nonneg (x j)


theorem accumulation (A : Matrix I T ℝ) (bad : LaterBad A (sigma/8))
    (base : 1 ≤ (gram A (pivots A)).det) :
    growth^(Fintype.card T - (pivots A).card) ≤ (A * Aᵀ).det := by
  have main (S : Finset T) (free : ∀ t ∈ S, t ∉ pivots A) :
      growth^S.card ≤ (gram A (pivots A ∪ S)).det := by
    induction S using Finset.induction_on_min with
    | empty => simpa using base
    | insert t S later ih =>
      have hn : t ∉ S := fun h => (lt_irrefl t) (later t h)
      have ht := free t (by simp)
      have prev := ih (fun j hj => free j (by simp [hj]))
      have hp : 0 < growth := by unfold growth; positivity
      have pos := (pow_pos hp S.card).trans_le prev
      have step := fixed_rank _ _ pos (augmented A _ bad t ht S later)
      have ins : pivots A ∪ insert t S = insert t (pivots A ∪ S) := by
        ext; simp
      rw [Finset.card_insert_of_notMem hn,pow_succ,ins,gram_insert A _ t (by simp [ht,hn])]
      exact (mul_le_mul_of_nonneg_right prev hp.le).trans step
  have h := main (Finset.univ \ pivots A) (by simp)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Finset.union_sdiff_of_subset (Finset.subset_univ _)] at h
  have e : restrictCols A Finset.univ = A := by ext; simp [restrictCols]
  simpa only [gram,e] using h

#print axioms accumulation


omit [Fintype I] [DecidableEq I] in
theorem unweight (A : Matrix I T ℝ) (w : T → ℝ)
    (bounds : ∀ t, 1/16 ≤ w t ∧ w t ≤ 1/2)
    (bad : LaterBad (Matrix.of fun i t => w t * A i t) sigma) :
    LaterBad A (sigma/8) := by
  intro t x past rep
  let y := fun j => (w t / w j) * x j
  have py : ∀ j, j ≤ t → y j = 0 := fun j hj => by simp [y,past j hj]
  have ry : (Matrix.of (fun i j => w j * A i j)) *ᵥ y =
      (Matrix.of (fun i j => w j * A i j)).col t := by
    funext i
    change (∑ j, w j * A i j * y j) = w t * A i t
    have e : ∑ j, A i j * x j = A i t := congrFun rep i
    rw [← e,Finset.mul_sum]
    apply Fintype.sum_congr
    intro j
    have hn : w j ≠ 0 := by linarith [(bounds j).1]
    unfold y
    field_simp
  have le : ∑ j, y j^2 ≤ 64 * ∑ j, x j^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have p : 0 < w j := by linarith [(bounds j).1]
    have a : 0 ≤ w t / w j := div_nonneg (by linarith [(bounds t).1]) p.le
    have b : w t / w j ≤ 8 := (div_le_iff₀ p).mpr (by linarith [(bounds t).2,(bounds j).1])
    unfold y
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith only [le,bad t y py ry]

/- Projection onto a maximal set of independent rows only needs to preserve
the kernel. This is where the full incidence system enters the estimate. -/
omit [Fintype I] [DecidableEq I] in
theorem project {P : Type} (C : Matrix P T ℝ) (A : Matrix I T ℝ)
    (ker : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0)
    (bad : LaterBad C (sigma/8)) : LaterBad A (sigma/8) := by
  intro t x past rep
  apply bad t x past
  have e := ker (x - Pi.single t 1) (by rw [mulVec_sub,mulVec_single_one,rep,sub_self])
  rwa [mulVec_sub,mulVec_single_one,sub_eq_zero] at e

def incidence {P : Type} (l r : T → P) : Matrix P T ℝ :=
  Matrix.of fun i t => (if i = l t then 1 else 0) - (if i = r t then 1 else 0)

theorem bound {P : Type} [Fintype P] (l r : T → P) (w : T → ℝ)
    (bounds : ∀ t, 1/16 ≤ w t ∧ w t ≤ 1/2)
    (bad : LaterBad (Matrix.of fun i t => w t * incidence l r i t) sigma)
    (A : Matrix I T ℝ)
    (ker : ∀ x, A *ᵥ x = 0 → incidence l r *ᵥ x = 0)
    (base : 1 ≤ (gram A (pivots A)).det)
    (num : (pivots A).card = Fintype.card I)
    (rp : Fintype.card I ≤ Fintype.card P)
    (empty : Fintype.card I = 0 → Fintype.card T = 0)
    (upper : (A * Aᵀ).det ≤ (2*(Fintype.card T:ℝ)/Fintype.card I)^Fintype.card I) :
    Fintype.card T ≤ 2^40 * Fintype.card P := by
  have lower := accumulation A (project _ A ker (unweight _ w bounds bad)) base
  rw [num] at lower
  exact count rp empty (lower.trans upper)

#print axioms bound


/-- Actual bad indices in the original, unfiltered time order. -/
def badAt {P : Type} (C : Matrix P T ℝ) (t : T) : Prop :=
  ¬ ∃ x : T → ℝ, (∀ j, j ≤ t → x j = 0) ∧ C *ᵥ x = C.col t ∧ ∑ j, x j ^ 2 ≤ sigma^2

theorem retain {P : Type} (C : Matrix P T ℝ) (S : Finset T)
    (hS : ∀ t ∈ S, badAt C t) :
    LaterBad (Matrix.of fun i (j : S) => C i j.val) sigma := by
  intro t x prev rep
  let z : T → ℝ := fun j => if h : j ∈ S then x ⟨j,h⟩ else 0
  have sums (f : T → ℝ) (hf : ∀ j, j ∉ S → f j = 0) :
      ∑ j, f j = ∑ j : S, f j.val := by
    rw [← Finset.sum_subtype S (fun j => Iff.rfl)]
    exact (Finset.sum_subset (Finset.subset_univ S) (fun j _ => hf j)).symm
  by_contra! le
  apply hS t t.property
  refine ⟨z,?_,?_,?_⟩
  · intro j hj
    unfold z
    split
    · exact prev _ hj
    · rfl
  · funext i
    change (∑ j, C i j * z j) = C i t
    rw [sums _ (fun j hj => by simp [z,hj])]
    simpa [z,Matrix.mulVec,dotProduct,Matrix.col] using congrFun rep i
  · rw [sums _ (fun j hj => by simp [z,hj])]
    simpa [z] using le

theorem integer_base (A : Matrix I T ℝ) (B : Matrix I I ℤ)
    (fac : gram A (pivots A) = (Int.castRingHom ℝ).mapMatrix B *
      ((Int.castRingHom ℝ).mapMatrix B)ᵀ) (nonzero : B.det ≠ 0) :
    1 ≤ (gram A (pivots A)).det := by
  rw [fac,det_mul,det_transpose,← RingHom.map_det,← pow_two,← sq_abs]
  have h : (1:ℝ) ≤ |(B.det:ℝ)| := by exact_mod_cast Int.one_le_abs nonzero
  exact one_le_pow₀ h

omit [LinearOrder T] [DecidableEq I] in
theorem trace_bound {P : Type} [Fintype P] (l r : T → P)
    (f : I → P) (inj : Function.Injective f) :
    let A := Matrix.of fun i j => incidence l r (f i) j
    (A * Aᵀ).trace ≤ 2 * (Fintype.card T:ℝ) := by
  intro A
  rw [Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  have col (j : T) : ∑ i, A i j * A i j ≤ 2 := by
    let q := fun p => incidence l r p j * incidence l r p j
    calc
      _ = ∑ p ∈ Finset.univ.image f, q p := (Finset.sum_image inj.injOn).symm
      _ ≤ ∑ p, q p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => mul_self_nonneg _)
      _ ≤ ∑ p, ((if p = l j then (1:ℝ) else 0) + (if p = r j then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro p _
        simp only [q,incidence,Matrix.of_apply]
        split <;> split <;> norm_num
      _ = 2 := by simp [Finset.sum_add_distrib]; norm_num
  exact (Finset.sum_le_sum (fun j _ => col j)).trans (by simp [mul_comm])

#print axioms retain
#print axioms integer_base
#print axioms trace_bound


def minor (A : Matrix I T ℝ) (e : I ≃ ↥(pivots A)) : Matrix I I ℝ :=
  Matrix.of fun i j => A i (e j).val

omit [DecidableEq I] in
theorem factor (A : Matrix I T ℝ) (e : I ≃ ↥(pivots A)) :
    gram A (pivots A) = minor A e * (minor A e)ᵀ := by
  ext i j
  rw [gram_entry,Matrix.mul_apply,Finset.sum_subtype (p := fun t => t ∈ pivots A)
    (pivots A) (fun _ => Iff.rfl)]
  exact (Equiv.sum_comp e (fun t => A i t.val * A j t.val)).symm

/-- Remaining geometric inputs: a choice of independent rows and the usual
determinant/trace inequality for row Gram matrices. -/
theorem selected {P : Type} [Fintype P] (l r : T → P) (w : T → ℝ)
    (bounds : ∀ t, 1/16 ≤ w t ∧ w t ≤ 1/2)
    (bad : LaterBad (Matrix.of fun i t => w t * incidence l r i t) sigma)
    (f : I → P) (inj : Function.Injective f)
    (ker : ∀ x, (Matrix.of fun i t => incidence l r (f i) t) *ᵥ x = 0 →
      incidence l r *ᵥ x = 0)
    (e : I ≃ ↥(pivots (Matrix.of fun i t => incidence l r (f i) t)))
    (nz : (minor (Matrix.of fun i t => incidence l r (f i) t) e).det ≠ 0)
    (amgm : ∀ M : Matrix I T ℝ, (M * Mᵀ).det ≤
      ((M * Mᵀ).trace / Fintype.card I)^Fintype.card I) :
    Fintype.card T ≤ 2^40 * Fintype.card P := by
  let A := Matrix.of fun i t => incidence l r (f i) t
  let B : Matrix I I ℤ := Matrix.of fun i j =>
    (if f i = l (e j).val then 1 else 0) - (if f i = r (e j).val then 1 else 0)
  have be : (Int.castRingHom ℝ).mapMatrix B = minor A e := by
    ext i j
    change ((B i j : ℤ) : ℝ) = _
    simp [B,minor,A,incidence]
  have nb : B.det ≠ 0 := by
    intro h
    apply nz
    change (minor A e).det = 0
    rw [← be,← RingHom.map_det,h,map_zero]
  have base := integer_base A B (by rw [be]; exact factor A e) nb
  apply bound l r w bounds bad A ker base _ (Fintype.card_le_of_injective f inj)
  · intro h
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun t => ?_⟩
    have h0 := Fintype.card_eq_zero_iff.mp h
    have step := project _ A ker (unweight _ w bounds bad) t (fun _ => 0)
      (fun _ _ => rfl) (by funext i; exact isEmptyElim i)
    norm_num [sigma] at step
  · refine (amgm A).trans (pow_le_pow_left₀ ?_ ?_ _)
    · apply div_nonneg _ (Nat.cast_nonneg _)
      rw [Matrix.trace]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    · exact div_le_div_of_nonneg_right (trace_bound l r f inj) (Nat.cast_nonneg _)
  · simpa using (Fintype.card_congr e).symm

#print axioms selected
/-- Specialization of retention to the weighted incidence system. -/
theorem weighted_retain {P : Type} (l r : T → P) (w : T → ℝ)
    (S : Finset T)
    (h : ∀ t ∈ S, badAt (Matrix.of fun i j => w j * incidence l r i j) t) :
    LaterBad (Matrix.of fun i (j : S) => w j.val *
      incidence (fun t : S => l t.val) (fun t : S => r t.val) i j) sigma :=
  retain _ S h

#print axioms weighted_retain
end BadColumns

