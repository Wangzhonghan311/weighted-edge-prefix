import BadColumns
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! The reverse pivot set in BadColumns is a column basis. A row basis
preserves its defining kernel and gives a nonsingular square restriction. -/
noncomputable section
namespace RankChoice
open BadColumns Matrix
open scoped Classical
set_option maxHeartbeats 900000

variable {P T I : Type} [Fintype T] [LinearOrder T]

def pivotMatrix (A : Matrix P T ℝ) : Matrix P ↥(pivots A) ℝ :=
  Matrix.of fun i t => A i t.val

/-- Extend a linear combination by zero off the pivot set. -/
def extend (A : Matrix P T ℝ) (x : ↥(pivots A) → ℝ) (t : T) :=
  if h : t ∈ pivots A then x ⟨t,h⟩ else 0

theorem extend_mul (A : Matrix P T ℝ) (x : ↥(pivots A) → ℝ) :
    A *ᵥ extend A x = pivotMatrix A *ᵥ x := by
  funext i
  change (∑ t, A i t * extend A x t) = ∑ t : ↥(pivots A), A i t.val * x t
  rw [← Finset.sum_subset (Finset.subset_univ (pivots A))
      (f := fun t => A i t * extend A x t) (fun t _ h => by simp [extend,h]),
    Finset.sum_subtype (F := (inferInstance : Fintype ↥(pivots A))) (p := fun t => t ∈ pivots A) (pivots A) (fun _ => Iff.rfl)]
  simp [extend]

/-- In a nonzero pivot dependence the earliest nonzero coordinate is
simultaneously a pivot and the leading term of a kernel vector. -/
theorem pivot_kernel (A : Matrix P T ℝ) (x : ↥(pivots A) → ℝ)
    (h : pivotMatrix A *ᵥ x = 0) : x = 0 := by
  let y := extend A x
  have hy : A *ᵥ y = 0 := (extend_mul A x).trans h
  let s := Finset.univ.filter fun t => y t ≠ 0
  funext t
  change x t = 0
  by_contra hn
  have ne : s.Nonempty := ⟨t.val,by simp [s,y,extend,hn]⟩
  let k := s.min' ne
  have hk : y k ≠ 0 := (Finset.mem_filter.mp (s.min'_mem ne)).2
  have hp : k ∈ pivots A := by
    by_contra he
    exact hk (by simp [y,extend,he])
  apply hk
  apply (Finset.mem_filter.mp hp).2 y hy
  intro j hj
  by_contra hne
  exact (not_le_of_gt hj) (s.min'_le j (by simp [s,hne]))

theorem independent (A : Matrix P T ℝ) :
    LinearIndependent ℝ (pivotMatrix A).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro x y h
  exact sub_eq_zero.mp (pivot_kernel A (x-y) (by rw [mulVec_sub,h,sub_self]))

/-- Failure of the pivot predicate supplies a dependence with a nonzero
coefficient at t and zero coefficients at every strictly earlier index. -/
theorem dependence (A : Matrix P T ℝ) (t : T) (ht : t ∉ pivots A) :
    ∃ z : T → ℝ, A *ᵥ z = 0 ∧ (∀ j, j < t → z j = 0) ∧ z t ≠ 0 := by
  by_contra! h
  exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

/-- Eliminate nonpivot coefficients in increasing order. At each step,
later coefficients may change, but previously cleared positions stay zero. -/
theorem reduce (A : Matrix P T ℝ) (x : T → ℝ) :
    ∃ y : T → ℝ, A *ᵥ y = A *ᵥ x ∧ ∀ j, j ∉ pivots A → y j = 0 := by
  have aux (s : Finset T) (hn : ∀ j ∈ s, j ∉ pivots A)
      (u : T → ℝ) (hu : ∀ j, j ∉ pivots A → j ∉ s → u j = 0)
      (tail : ∀ j, j ∉ pivots A → j ∉ s → ∀ k ∈ s, j < k) :
      ∃ v : T → ℝ, A *ᵥ v = A *ᵥ u ∧ ∀ j, j ∉ pivots A → v j = 0 := by
    induction s using Finset.induction_on_min generalizing u with
    | empty => exact ⟨u,rfl,fun j hj => hu j hj (by simp)⟩
    | insert t s first ih =>
      obtain ⟨z,hz,hbefore,hzt⟩ := dependence A t (hn t (by simp))
      let w := u - (u t / z t) • z
      have equal : A *ᵥ w = A *ᵥ u := by
        unfold w
        rw [mulVec_sub,mulVec_smul,hz,smul_zero,sub_zero]
      have clear : ∀ j, j ∉ pivots A → j ∉ s → w j = 0 := by
        intro j hj hjs
        by_cases e : j = t
        · subst j
          simp [w,div_mul_cancel₀ _ hzt]
        have he : j ∉ insert t s := by simp [e,hjs]
        have p := tail j hj he t (by simp)
        simp [w,hu j hj he,hbefore j p]
      have rest : ∀ j, j ∉ pivots A → j ∉ s → ∀ k ∈ s, j < k := by
        intro j hj hjs k hk
        by_cases e : j = t
        · exact e.symm ▸ first k hk
        · exact tail j hj (by simp [e,hjs]) k (by simp [hk])
      obtain ⟨v,hv,hzero⟩ := ih (fun j hj => hn j (by simp [hj])) w clear rest
      exact ⟨v,hv.trans equal,hzero⟩
  exact aux (Finset.univ \ pivots A) (by simp) x
    (fun j hj hn => (hn (by simp [hj])).elim)
    (fun j hj hn => (hn (by simp [hj])).elim)


/-- Every output vector has a representation on the pivot columns alone. -/
theorem spanning (A : Matrix P T ℝ) (x : T → ℝ) :
    ∃ c : ↥(pivots A) → ℝ, pivotMatrix A *ᵥ c = A *ᵥ x := by
  obtain ⟨y,hy,off⟩ := reduce A x
  let c := fun j : ↥(pivots A) => y j.val
  have e : extend A c = y := by
    funext j
    by_cases h : j ∈ pivots A
    · simp [extend,c,h]
    · simp [extend,h,off j h]
  exact ⟨c,by rw [← extend_mul,e,hy]⟩

theorem pivot_span (A : Matrix P T ℝ) :
    Submodule.span ℝ (Set.range (pivotMatrix A).col) =
      Submodule.span ℝ (Set.range A.col) := by
  rw [← Matrix.range_mulVecLin,← Matrix.range_mulVecLin]
  ext v
  rw [LinearMap.mem_range,LinearMap.mem_range]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨extend A c,extend_mul A c⟩
  · rintro ⟨x,rfl⟩
    exact spanning A x

theorem rank_eq_pivots (A : Matrix P T ℝ) :
    A.rank = Fintype.card ↥(pivots A) := by
  rw [Matrix.rank_eq_finrank_span_cols,← pivot_span]
  exact finrank_span_eq_card (independent A)

theorem minor_ne_zero [Fintype I] [DecidableEq I] (A : Matrix I T ℝ)
    (e : I ≃ ↥(pivots A)) : (minor A e).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact (independent A).comp e e.injective

def rows (C : Matrix P T ℝ) (f : I → P) : Matrix I T ℝ :=
  Matrix.of fun i j => C (f i) j

omit [LinearOrder T] in
theorem kernel_of_span (C : Matrix P T ℝ) (f : I → P)
    (span : Submodule.span ℝ (Set.range (C.row ∘ f)) =
      Submodule.span ℝ (Set.range C.row)) (x : T → ℝ) :
    rows C f *ᵥ x = 0 ↔ C *ᵥ x = 0 := by
  constructor
  · intro hx
    funext p
    have h : C.row p ∈ Submodule.span ℝ (Set.range (C.row ∘ f)) := by
      rw [span]
      exact Submodule.subset_span ⟨p,rfl⟩
    change C.row p ⬝ᵥ x = 0
    refine Submodule.span_induction (p := fun v _ => v ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨i,rfl⟩
      exact congrFun hx i
    · exact zero_dotProduct x
    · intro a b _ _ ha hb
      rw [add_dotProduct,ha,hb,add_zero]
    · intro r a _ ha
      rw [smul_dotProduct,ha,smul_zero]
  · intro hx
    exact funext fun i => congrFun hx (f i)

theorem same_pivots (C : Matrix P T ℝ) (A : Matrix I T ℝ)
    (ker : ∀ x, A *ᵥ x = 0 ↔ C *ᵥ x = 0) : pivots A = pivots C := by
  ext j
  simp only [pivots,Finset.mem_filter,ker]

omit [LinearOrder T] in
/-- Choose a row basis in the original index set and enumerate it by Fin rank.
The rank-zero case has an empty enumeration. -/
theorem row_basis [Fintype P] (C : Matrix P T ℝ) :
    ∃ f : Fin C.rank → P, Function.Injective f ∧
      LinearIndependent ℝ (rows C f).row ∧
      ∀ x, rows C f *ᵥ x = 0 ↔ C *ᵥ x = 0 := by
  obtain ⟨J,g,inj,span,ind⟩ := exists_linearIndependent' ℝ C.row
  let : Fintype J := Fintype.ofInjective g inj
  have card : Fintype.card J = C.rank := by
    rw [Matrix.rank_eq_finrank_span_row,← span]
    exact (finrank_span_eq_card ind).symm
  let b : Fin C.rank ≃ J := (Fintype.equivFinOfCardEq card).symm
  refine ⟨g ∘ b,inj.comp b.injective,ind.comp b b.injective,?_⟩
  intro x
  have eq : Set.range (C.row ∘ (g ∘ b)) = Set.range (C.row ∘ g) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨b i,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨b.symm j,by simp⟩
  exact kernel_of_span C _ (by rw [eq,span]) x


/-- The selected rows and the original matrix have the very same pivot
finset. This statement uses exactly the matrix expression in BadColumns.selected. -/
theorem choose_rows [Fintype P] (C : Matrix P T ℝ) :
    ∃ f : Fin C.rank → P, Function.Injective f ∧
      LinearIndependent ℝ (Matrix.of fun i t => C (f i) t).row ∧
      (∀ x, (Matrix.of fun i t => C (f i) t) *ᵥ x = 0 ↔ C *ᵥ x = 0) ∧
      pivots (Matrix.of fun i t => C (f i) t) = pivots C ∧
      ∃ e : Fin C.rank ≃ ↥(pivots (Matrix.of fun i t => C (f i) t)),
        (minor (Matrix.of fun i t => C (f i) t) e).det ≠ 0 := by
  obtain ⟨f,inj,ind,ker⟩ := row_basis C
  have same := same_pivots C (rows C f) ker
  have card : Fintype.card (Fin C.rank) = Fintype.card ↥(pivots (rows C f)) := by
    rw [Fintype.card_fin,same]
    exact rank_eq_pivots C
  let e := Fintype.equivOfCardEq card
  exact ⟨f,inj,ind,ker,same,e,minor_ne_zero (rows C f) e⟩

#print axioms independent
#print axioms spanning
#print axioms rank_eq_pivots
#print axioms choose_rows

section Application
variable [Fintype P]

/-- The only additional inequality requested from the caller is the Gram
determinant/trace bound on precisely the selected dimension. -/
theorem selected_of_amgm (l r : T → P) (w : T → ℝ)
    (bounds : ∀ t, 1/16 ≤ w t ∧ w t ≤ 1/2)
    (bad : LaterBad (Matrix.of fun i t => w t * incidence l r i t) sigma)
    (amgm : ∀ M : Matrix (Fin (incidence l r).rank) T ℝ, (M * Mᵀ).det ≤
       ((M * Mᵀ).trace / ((incidence l r).rank : ℝ))^(incidence l r).rank) :
    Fintype.card T ≤ 2^40 * Fintype.card P := by
  obtain ⟨f,inj,_,ker,_,e,nz⟩ := choose_rows (incidence l r)
  apply BadColumns.selected l r w bounds bad f inj (fun x => (ker x).mp) e nz
  simpa only [Fintype.card_fin] using amgm

/-- Apply the bound to any subset of bad columns using the original order and
the original badness test. Only the Gram AM-GM theorem remains a parameter. -/
theorem bad_subset_bound (l r : T → P) (w : T → ℝ)
    (bounds : ∀ t, 1/16 ≤ w t ∧ w t ≤ 1/2)
    (S : Finset T)
    (bad : ∀ t ∈ S, badAt (Matrix.of fun i j => w j * incidence l r i j) t)
    (amgm : ∀ (n : ℕ) (M : Matrix (Fin n) ↥S ℝ),
      (M * Mᵀ).det ≤ ((M * Mᵀ).trace / (n : ℝ))^n) :
    S.card ≤ 2^40 * Fintype.card P := by
  have b := weighted_retain l r w S bad
  have c := selected_of_amgm (fun j : S => l j.val) (fun j : S => r j.val)
    (fun j : S => w j.val) (fun j => bounds j.val) b (amgm _)
  simpa only [Fintype.card_coe] using c

/-- The count in Lemma 4, for the entire original weighted incidence system. -/
theorem bad_count (l r : T → P) (w : T → ℝ)
    (bounds : ∀ t, 1/16 ≤ w t ∧ w t ≤ 1/2)
    (amgm : ∀ {J : Type} [Fintype J] (n : ℕ) (M : Matrix (Fin n) J ℝ),
      (M * Mᵀ).det ≤ ((M * Mᵀ).trace / (n : ℝ))^n) :
    (Finset.univ.filter
      (badAt (Matrix.of fun i j => w j * incidence l r i j))).card ≤
      2^40 * Fintype.card P :=
  bad_subset_bound l r w bounds _ (fun _ h => (Finset.mem_filter.mp h).2) (fun n M => amgm n M)

#print axioms selected_of_amgm
#print axioms bad_subset_bound
#print axioms bad_count
end Application
end RankChoice

