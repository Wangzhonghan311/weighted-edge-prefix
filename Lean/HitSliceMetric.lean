import HitSlicePath

/-! All comparisons below refer to the original N (projected price
one-norm) on the same finite sampling of the real polygonal path. -/
noncomputable section
namespace HitSlice
open EdgePrefix EdgePrefix.RealTree RunInput ClockPath ShiftGeom.Steps MetricGeom
open CutGeom CutGeom.Scene Cross
open scoped Classical
set_option maxHeartbeats 1200000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L B : ℝ}
  {X : Fin n → Active p L → ℝ} {u : UnitGroup v p L} {a : Allocation p L B X} {E : Type}

theorem tri (r : ℕ) (x y z : Ball n L) : N r x z ≤ N r x y + N r y z :=
  gap_tri _ _ _

theorem symN (r : ℕ) (x y : Ball n L) : N r x y = N r y x := gap_symm _ _

theorem via {r t : ℕ} (h : r ≤ t) (x y z : Ball n L) :
    N r x z ≤ N r x y + N t y z :=
  (tri r x y z).trans (add_le_add le_rfl (N_mono h _ _))

theorem via' {r t : ℕ} (h : r ≤ t) (x y z : Ball n L) :
    N r x z ≤ N r x y + N t z y := by rw [symN t z y]; exact via h _ _ _

namespace Batch
variable (b : Batch u a E) (k : b.Grid)
local notation "M" => Ends v p L
local notation "R" => Active p L
local notation "G" => b.scene k
local notation "P" => b.motion k
local notation "Z" => b.distances

theorem birth_eq {A : M} (ma : A ∈ b.marks) :
    k.q.read ((G).birth A) = start A := k.birth A ma

theorem visit_eq {A : M} {l : R} (ma : A ∈ b.marks) (ml : l ∈ b.witnesses A) :
    k.q.read ((P).visit A l) = b.visit A l := (k.ends A ma l ml).1

theorem born_before {A : M} (ma : A ∈ b.marks) {j : ℕ} (h : (G).birth A ≤ j) :
    start A ≤ k.q.read j := (b.birth_eq k ma).ge.trans (k.q.mono h)

theorem order {A C : M} (ma : A ∈ b.marks) (mc : C ∈ b.marks)
    (h : (G).birth A ≤ (G).birth C) : timeAt A ≤ timeAt C := by
  have starter := (b.born_before k ma h).trans (b.birth_eq k mc).le
  simpa only [depth_start] using depth_mono starter

theorem at_depth {A : M} (ma : A ∈ b.marks) :
    depth (k.q.read ((G).birth A)) = timeAt A := by rw [b.birth_eq k ma,depth_start]

theorem travel (l : R) (j h : ℕ) (jh : j ≤ h) :
    b.delta k l j h ≤ (P).arc l h - (P).arc l j := by
  have xy := k.q.mono jh
  apply (ShiftGeom.Prices.walk (a.path l)).motion _ _ _ xy
  intro t jt th
  rw [ShiftGeom.Steps.depth,show (a.schedule l).n = n from rfl,ite_eq_right (not_lt.mpr (th.trans (k.q.range h).2))]
  exact depth_mono jt

theorem directed : Detour.Hidden.Directed (G) (P) (b.delta k) (Z).W := by
  refine ⟨fun _ _ _ _ _ => gap_nonneg _ _,fun l _ j h jh => b.travel k l j h jh,
    ?_,?_,fun _ _ _ _ h => h⟩
  · intro l _ j h t jh _
    exact via (depth_mono (k.q.mono jh)) _ _ _
  · intro A ma l _ j h _ _
    unfold delta
    rw [b.at_depth k ma]
    have t := tri (timeAt A) ((a.path l).z (k.q.read ((G).birth A)))
      ((a.path l).z (k.q.read j)) ((a.path l).z (k.q.read h))
    have e := tri (timeAt A) ((a.path l).z (k.q.read j))
      (ballAt u A) ((a.path l).z (k.q.read h))
    rw [symN _ _ (ballAt u A)] at e
    exact t.trans ((add_le_add le_rfl e).trans_eq (add_assoc _ _ _).symm)

def Separated : Prop :=
  ∀ A ∈ b.marks, ∀ C ∈ b.marks, A ≠ C → sizeAt u A = sizeAt u C →
    timeAt A ≤ timeAt C → Marks.theta*sizeAt u A < N (timeAt A) (ballAt u A) (ballAt u C)

theorem separated {s : Finset (M)} {f : (M) → (M)}
    (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s f)
    (sub : ∀ A ∈ b.marks, A ∈ s) : b.Separated :=
  fun A ma C mc => sel.sep _ (sub A ma) _ (sub C mc)

theorem holds {A : M} {l : R} (ma : A ∈ b.marks) (ml : l ∈ b.witnesses A)
    (cap : sizeAt u A ≤ B) :
    (G).birth A ≤ (P).visit A l ∧ (P).visit A l ≤ (G).finish A l ∧
    (P).arc l ((P).visit A l) - (P).arc l ((G).birth A) ≤ (G).H * (G).b A := by
  obtain ⟨sv,_,delay,_⟩ := b.visit_ok ml
  obtain ⟨v,f⟩ := k.ends A ma l ml
  refine ⟨(k.q.le (k.birth A ma) v).mpr sv,(k.q.le v f).mpr (b.finish_ok ml cap).1,?_⟩
  change (a.schedule l).value (k.q.read ((P).visit A l)) -
    (a.schedule l).value (k.q.read ((G).birth A)) ≤ _
  rw [b.birth_eq k ma,b.visit_eq k ma ml]
  exact delay

theorem post {A : M} {l : R} (ma : A ∈ b.marks) (ml : l ∈ b.witnesses A)
    (cap : sizeAt u A ≤ B) {j : ℕ} (vj : (P).visit A l ≤ j) (jf : j ≤ (G).finish A l) :
    (P).err A l j ≤ radius * sizeAt u A := by
  obtain ⟨_,_,endpt,earlier⟩ := b.finish_ok ml cap
  have jl : b.visit A l ≤ k.q.read j := (b.visit_eq k ma ml).ge.trans (k.q.mono vj)
  have jr : k.q.read j ≤ b.finish A l := (k.q.mono jf).trans (k.ends A ma l ml).2.le
  change a.error u A l (k.q.read j) ≤ _
  rcases jr.eq_or_lt with eq|lt
  · rw [eq,endpt]
  · exact (earlier _ jl lt).le

theorem geometry (cap : ∀ A ∈ b.marks, sizeAt u A ≤ B) (sep : b.Separated) :
    (G).Geometry (P) Marks.theta (Z).r := by
  refine ⟨fun A _ => (size_bounds u A).1,
    fun l j h e => (a.schedule l).clock.mono (k.q.mono e),
    fun A ma _ ml => b.holds k ma ml (cap A ma),
    fun A ma _ ml _ vj jf => b.post k ma ml (cap A ma) vj jf,
    fun A ma C mc ne eq ac => sep A ma C mc ne eq (b.order k ma mc ac),?_⟩
  intro A ma C mc ac l j h aj ch
  have ord := b.order k ma mc ac
  have x := b.born_before k ma aj
  have y := b.born_before k ma (ac.trans ch)
  let z := fun i => (a.path l).z (k.q.read i)
  have bound : N (timeAt A) (ballAt u A) (ballAt u C) ≤
      a.error u A l (k.q.read j) + a.error u C l (k.q.read h) + N (timeAt A) (z j) (z h) := by
    have e := via' ord (ballAt u A) (z h) (ballAt u C)
    have t := tri (timeAt A) (ballAt u A) (z j) (z h)
    exact e.trans ((add_le_add t le_rfl).trans_eq (add_right_comm _ _ _))
  rcases le_total j h with jh|hj
  · left
    exact bound.trans (add_le_add le_rfl (a.motion l (i := A.1.val.val) x (k.q.mono jh)
      (k.q.range h).2))
  · right
    rw [symN _ (z j) (z h)] at bound
    exact bound.trans (add_le_add le_rfl (a.motion l (i := A.1.val.val) y (k.q.mono hj)
      (k.q.range j).2))

def Fit : Prop := ∀ A ∈ b.marks, b.f A (b.uses A) ≤ 66*sizeAt u A

theorem pathData (large : 1 ≤ b.H) (fit : b.Fit) :
    (G).PathData (P) (Z) (b.delta k) := by
  refine ⟨?_,?_,fit,fun _ _ _ _ j h aj jh hf over => ⟨j,h,aj,jh,hf,over⟩,?_,?_⟩
  · change radius ≤ 9*b.H
    unfold radius
    linarith
  · intro A ma l ml
    change a.error u A l (start A) ≤ a.error u A l (k.q.read ((P).visit A l)) +
      ((a.schedule l).value (k.q.read ((P).visit A l)) -
        (a.schedule l).value (k.q.read ((G).birth A)))
    rw [b.visit_eq k ma ml,b.birth_eq k ma]
    obtain ⟨sv,vt,_⟩ := b.visit_ok ml
    have lip := (abs_le.mp (a.error_lip u A l le_rfl sv vt)).1
    linarith only [lip]
  · intro A ma C mc l _ j ac _
    have ord := b.order k ma mc ac
    let z := (a.path l).z (k.q.read j)
    have t := tri (timeAt C) z (ballAt u C) (b.price (b.uses C))
    rw [symN _ z (ballAt u C)] at t
    exact ⟨(via ord (ballAt u A) z _).trans (add_le_add le_rfl t),
      (via' ord (ballAt u A) _ z).trans (add_le_add le_rfl t)⟩
  · intro V mv C mc l _ j vc _
    unfold delta
    rw [b.at_depth k mv,b.birth_eq k mv]
    let z := (a.path l).z (k.q.read j)
    have t := tri (timeAt C) z (ballAt u C) (b.price (b.uses C))
    rw [symN _ z (ballAt u C)] at t
    exact (via (b.order k mv mc vc) ((a.path l).z (start V)) z _).trans
      ((add_le_add le_rfl t).trans_eq (add_assoc _ _ _).symm)

#print axioms directed
#print axioms geometry
#print axioms pathData
end Batch
end HitSlice
