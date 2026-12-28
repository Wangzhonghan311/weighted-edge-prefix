import HitSliceMesh
import ClockPathVisit

/-! Apply the common refinement to actual RealTree endpoints, the
unmodified physical rows, proportional lengths and their shortening tails. -/
noncomputable section
namespace HitSlice
open EdgePrefix EdgePrefix.RealTree RunInput ClockPath ShiftGeom.Steps MetricGeom
open CutGeom CutGeom.Scene Cross
open scoped Classical
set_option maxHeartbeats 900000

def radius : ℝ := 1/2^78
def mult (H : ℝ) : ℝ := 2^75*H
def width (H : ℝ) : ℝ := 100*mult H

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L B : ℝ}
  {X : Fin n → Active p L → ℝ} {u : UnitGroup v p L} {a : Allocation p L B X} {E : Type}

/-- An unsplit subfamily in Lemma 7. A label is a single terminal price,
physical supporting row and scale, regardless of the number of users. -/
structure Batch (u : UnitGroup v p L) (a : Allocation p L B X) (E : Type) where
  H : ℝ
  marks : List (Ends v p L)
  labels : List E
  uses : Ends v p L → E
  be : E → ℝ
  owner : E → Active p L
  price : E → Ball n L

namespace Batch
variable (b : Batch u a E)
local notation "M" => Ends v p L
local notation "R" => Active p L

def rows (p : RealTree.Price m n) (L : ℝ) := (Finset.univ : Finset (Active p L)).toList

/-- We can use all eligible physical rows. The sharper r/8 from the
paper is sufficient, as is the smaller error in Allocation.Visit. -/
def near (A : M) (l : R) (t : ℝ) :=
  start A ≤ t ∧ t ≤ pre n ∧ a.delay A l t ≤ b.H * sizeAt u A ∧
  a.error u A l t ≤ radius * sizeAt u A / 4

def witnesses (A : M) := (rows p L).filter fun l => decide (∃ t, b.near A l t)

theorem mem {A : M} {l : R} : l ∈ b.witnesses A ↔ ∃ t, b.near A l t := by
  simp [witnesses,rows]

theorem of_visit {A : M} {l : R} {t : ℝ} (h : a.Visit u A l b.H t) :
    l ∈ b.witnesses A := by
  refine b.mem.mpr ⟨t,h.1,h.2.1,h.2.2.1,h.2.2.2.trans ?_⟩
  unfold radius
  linarith only [(size_bounds u A).1]

def visit (A : M) (l : R) :=
  if h : l ∈ b.witnesses A then (b.mem.mp h).choose else start A

theorem visit_ok {A : M} {l : R} (h : l ∈ b.witnesses A) :
    b.near A l (b.visit A l) := by
  rw [visit,dite_eq_left h]
  exact (b.mem.mp h).choose_spec

def EndsAt (A : M) (l : R) (t : ℝ) :=
  b.visit A l ≤ t ∧ t ≤ pre n ∧ a.error u A l t = radius * sizeAt u A ∧
  ∀ s, b.visit A l ≤ s → s < t → a.error u A l s < radius * sizeAt u A

def finish (A : M) (l : R) :=
  if h : ∃ t, b.EndsAt A l t then h.choose else pre n

theorem finish_ok {A : M} {l : R} (h : l ∈ b.witnesses A) (cap : sizeAt u A ≤ B) :
    b.EndsAt A l (b.finish A l) := by
  obtain ⟨_,vt,_,small⟩ := b.visit_ok h
  have rp : 0 ≤ radius * sizeAt u A :=
    mul_nonneg (by unfold radius; positivity) (size_bounds u A).1.le
  have bound : radius * sizeAt u A ≤ B :=
    (mul_le_of_le_one_left (size_bounds u A).1.le (by norm_num [radius])).trans cap
  have ex : ∃ t, b.EndsAt A l t := first vt (a.error_continuous u A l).continuousOn
    (small.trans (by linarith only [rp])) (bound.trans (a.error_tail u A l))
  rw [finish,dite_eq_left ex]
  exact ex.choose_spec

def atBirth (u : UnitGroup v p L) (a : Allocation p L B X) (A : M) (l : R) := a.error u A l (start A)
def f (A : M) (e : E) := N (timeAt A) (ballAt u A) (b.price e)
def rowErr (l : R) (A : M) (e : E) :=
  N (timeAt A) ((a.path l).z (start A)) (b.price e)

def distances : Distances ℝ (M) E (R) :=
  ⟨radius,width b.H,b.f,b.rowErr⟩

def traces : Traces (M) E (R) where
  marks := b.marks
  labels := b.labels
  rows := b.witnesses
  birth := start
  visit := b.visit
  finish := b.finish
  err := a.error u
  low A e := b.f A e - 200*b.be e
  high A e := b.f A e + 200*b.be e
  top A := radius * sizeAt u A

abbrev Grid := b.traces.Grid (pre n)

theorem grid (cap : ∀ A ∈ b.marks, sizeAt u A ≤ B) : Nonempty b.Grid := by
  apply Traces.grid
  refine ⟨by unfold pre; positivity,?_,?_,?_⟩
  · intro A _
    exact ⟨by unfold traces start ShiftGeom.Steps.birth pre; dsimp; positivity,birth_end A.1.val⟩
  · intro A _
    exact mul_nonneg (by unfold radius; positivity) (size_bounds u A).1.le
  · intro A ma l ml
    obtain ⟨sv,_,_,lo⟩ := b.visit_ok ml
    obtain ⟨vf,ft,eq,_⟩ := b.finish_ok ml (cap A ma)
    exact ⟨sv,vf,ft,(a.error_continuous u A l).continuousOn,lo,eq⟩

variable (k : b.Grid)

/-- Use the actual (unstretched) depth. The mesh never leaves [0,2n]. -/
def depth (t : ℝ) : ℕ := ⌊(t+1)/2⌋₊

theorem depth_mono : Monotone depth :=
  fun _ _ h => Nat.floor_mono (by linarith)

theorem depth_start (A : M) : depth (start A) = timeAt A := by
  unfold depth start ShiftGeom.Steps.birth pre timeAt
  rw [show (2*(A.1.val.val:ℝ)+1+1)/2 = ((A.1.val.val+1:ℕ):ℝ) by push_cast; ring,
    Nat.floor_natCast]

def delta (l : R) (j h : ℕ) := N (depth (k.q.read j)) ((a.path l).z (k.q.read j))
    ((a.path l).z (k.q.read h))

/-- The deletion test ranges over all pairs on the sampled path. This
discrete version suffices because every charged position and intervening
birth is sampled. No statement about unobserved peaks is needed. -/
def hidden (A : M) (l : R) :=
  ∃ j h, k.q.rank (start A) ≤ j ∧ j ≤ h ∧ h ≤ k.q.rank (b.finish A l) ∧
    width b.H * sizeAt u A < b.delta k l j h

def scene : Scene ℝ (M) E (R) where
  marks := b.marks
  labels := b.labels
  b := sizeAt u
  be := b.be
  birth A := k.q.rank (start A)
  uses := b.uses
  owner := b.owner
  rows := rows p L
  H := b.H
  dist := fun A l => a.error u A l (start A)
  witnesses := b.witnesses
  finish A l := k.q.rank (b.finish A l)
  hidden := b.hidden k

def motion : Motion ℝ (M) (R) where
  arc l j := (a.schedule l).value (k.q.read j)
  visit A l := k.q.rank (b.visit A l)
  err A l j := a.error u A l (k.q.read j)
  sep A C := N (timeAt A) (ballAt u A) (ballAt u C)

theorem windows : Windows (b.scene k) (b.motion k) b.distances k.cs := by
  refine ⟨k.chain,?_,?_,k.runs,?_⟩
  · intro A ma c mc e me
    have cut := k.cuts A ma c mc
    exact ⟨cut _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,me,List.mem_cons_self⟩)),
      cut _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨e,me,List.mem_cons_of_mem _ List.mem_cons_self⟩))⟩
  · intro A ma c mc C mC l ml
    have cut := k.cuts A ma c mc
    have both (x : ℝ) (hx : x ∈ [a.error u A l (b.visit C l),a.error u A l (b.finish C l)]) :=
      cut x (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨C,mC,List.mem_flatMap.mpr ⟨l,ml,hx⟩⟩))
    have ev : k.q.read (k.q.rank (b.visit C l)) = b.visit C l := (k.ends C mC l ml).1
    have ef : k.q.read (k.q.rank (b.finish C l)) = b.finish C l := (k.ends C mC l ml).2
    change Height.Cut c (a.error u A l (k.q.read (k.q.rank (b.visit C l)))) ∧
      Height.Cut c (a.error u A l (k.q.read (k.q.rank (b.finish C l))))
    rw [ev,ef]
    exact ⟨both _ List.mem_cons_self,both _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · intro A ma l ml j vj _
    have bound : start A ≤ k.q.read j := (b.visit_ok ml).1.trans
      ((k.ends A ma l ml).1.ge.trans (k.q.mono vj))
    exact (le_abs_self _).trans (a.error_lip u A l bound (k.q.mono (Nat.le_succ j))
      (k.q.range _).2)

theorem length :
    tot (b.scene k).rows (fun l => (b.motion k).arc l k.q.last - (b.motion k).arc l 0) ≤
      RadiusGeom.withTails B X := by
  apply le_trans _ a.total_length
  rw [← GridGeom.Table.sum_rows]
  apply Cross.mono
  intro l _
  exact (sub_le_self _ ((a.schedule l).clock.lower (k.q.read 0))).trans
    ((a.schedule l).clock.upper _)

#print axioms finish_ok
#print axioms grid
#print axioms windows
#print axioms length
end Batch
end HitSlice
