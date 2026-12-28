/-
Lemma 7, lines 678–736. Finite refinement of the first-hit height intervals.
Heights are partitioned once PER MARK for all its witness rows. Spatial atoms
on physical rows are separate and common to all marks in one residue.
We clear denominators; no division, Archimedean or completeness assumption.
-/
import Transfer
import Cross

open Lean.Grind Std Cross Transfer
set_option maxHeartbeats 1800000
namespace Height
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {I M E S : Type}

noncomputable def takeIf (P : Prop) (v : R) : R := by
  classical
  exact if P then v else 0

theorem posTake {P : Prop} {v : R} (h : 0 ≤ v) : 0 ≤ takeIf P v := by
  unfold takeIf; split <;> grind

theorem sumPos (xs : List I) {f : I → R} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ tot xs f := by
  have cmp := Cross.mono xs (f := fun _ => 0) h
  rw [Cross.zero xs (fun _ _ => rfl)] at cmp
  exact cmp

theorem oneTerm (xs : List I) {f : I → R} (h : ∀ x ∈ xs, 0 ≤ f x)
    {x : I} (hx : x ∈ xs) : f x ≤ tot xs f := by
  induction xs with
  | nil => simp at hx
  | cons a l ih =>
    have ha := h a (by simp)
    have rest := fun b (hb : b ∈ l) => h b (List.mem_cons_of_mem _ hb)
    rw [Cross.cons]
    rcases List.mem_cons.mp hx with eq|mem
    · have := sumPos l rest
      grind
    · have := ih rest mem
      grind

structure Cell (R : Type) where
  lo : R
  y : R
  hi : R

def Cell.len (c : Cell R) := c.hi - c.lo

/-- Closed cells are used for bounds. A point shared by two cells has length zero. -/
inductive Chain : R → R → List (Cell R) → Prop where
  | nil (a : R) : Chain a a []
  | cons {c : Cell R} {b : R} {cs : List (Cell R)} :
      c.lo < c.y → c.y < c.hi → Chain c.hi b cs → Chain c.lo b (c::cs)

variable {a b : R} {cs : List (Cell R)}
theorem Chain.props (h : Chain a b cs) :
    a ≤ b ∧ tot cs Cell.len = b-a ∧ cs.Nodup ∧
    ∀ c ∈ cs, a ≤ c.lo ∧ c.lo < c.y ∧ c.y < c.hi ∧ c.hi ≤ b := by
  induction h with
  | nil t => simp; grind
  | @cons c b l left right tail ih =>
    rcases ih with ⟨ab,eq,nd,inside⟩
    rw [Cross.cons,List.nodup_cons,eq]
    refine ⟨by grind, by unfold Cell.len; grind, ⟨?_,nd⟩,?_⟩
    · intro mem
      have := inside c mem
      grind
    · intro x hx
      rcases List.mem_cons.mp hx with e|m
      · grind
      · have := inside x m
        grind

/-- Any subcollection of the chain contained in [u,v] costs at most v-u,
including disconnected subcollections. -/
theorem Chain.pack (h : Chain a b cs) (P : Cell R → Prop) (u v : R)
    (uv : u ≤ v) (fit : ∀ c ∈ cs, P c → u ≤ c.lo ∧ c.hi ≤ v) :
    tot cs (fun c => takeIf (P c) c.len) ≤ v-u := by
  induction h generalizing u with
  | nil => rw [Cross.nil]; grind
  | @cons c b l left right tail ih =>
    have restr := fun x (m : x ∈ l) => fit x (List.mem_cons_of_mem _ m)
    rw [Cross.cons]
    by_cases pc : P c
    · have first := fit c List.mem_cons_self pc
      have t := ih c.hi first.2 (fun x m p =>
        ⟨(tail.props.2.2.2 x m).1,(restr x m p).2⟩)
      rw [show takeIf (P c) c.len = c.hi-c.lo by simp [takeIf,pc,Cell.len]]
      grind
    · rw [show takeIf (P c) c.len = 0 by simp [takeIf,pc]]
      have t := ih u uv restr
      grind

/-- Refinement at the two endpoints of every label band. No assumption
that a nondirect cell has a particular final recipient. -/
def Cut (c : Cell R) (v : R) : Prop := v ≤ c.lo ∨ c.hi ≤ v
def Refined (p : Plan R M E S) (A : M) (cs : List (Cell R)) : Prop :=
  ∀ c ∈ cs, ∀ e ∈ p.labels,
    Cut c (p.f A e - 200*p.be e) ∧ Cut c (p.f A e + 200*p.be e)

/-- Same union for all witnesses, tested at an interior point of each cell. -/
def Covered (p : Plan R M E S) (A : M) (c : Cell R) : Prop :=
  ∃ e ∈ p.labels, Receives p A e ∧ Band p A c.y e

noncomputable def unionLen (p : Plan R M E S) (A : M) (cs : List (Cell R)) :=
  tot cs (fun c => takeIf (Covered p A c) c.len)

variable (p : Plan R M E S)

/-- Sampling at c.y is exact after refinement. Even both endpoints
belong to the closed band, independently of which row supplied c.y. -/
theorem bandOnCell {A : M} {e : E} {cell : Cell R} (h : Chain a b cs)
    (cuts : Refined p A cs) (mc : cell ∈ cs) (me : e ∈ p.labels)
    (band : Band p A cell.y e) :
    p.f A e - 200*p.be e ≤ cell.lo ∧ cell.hi ≤ p.f A e + 200*p.be e := by
  have inside := h.props.2.2.2 cell mc
  have cut := cuts cell mc e me
  unfold Cut at cut
  rcases band with ⟨left,right⟩
  grind

theorem unionBound (A : M) (h : Chain a b cs) (cuts : Refined p A cs)
    (pos : ∀ e ∈ p.labels, 0 ≤ p.be e) :
    unionLen p A cs ≤ tot p.labels (fun e => takeIf (Receives p A e) (400*p.be e)) := by
  let f := fun c : Cell R => fun e =>
    takeIf (Receives p A e ∧ Band p A c.y e) c.len
  have sub : unionLen p A cs ≤ tot cs (fun c => tot p.labels (f c)) := by
    apply Cross.mono
    intro c mc
    have ci := h.props.2.2.2 c mc
    have pc : 0 ≤ c.len := by unfold Cell.len; grind
    have nf : ∀ e ∈ p.labels, 0 ≤ f c e := fun _ _ => posTake pc
    by_cases ok : Covered p A c
    · rw [show takeIf (Covered p A c) c.len = c.len by simp [takeIf,ok]]
      rcases ok with ⟨e,me,good⟩
      have t := oneTerm p.labels nf me
      rw [show f c e = c.len by simp [f,takeIf,good.1,good.2]] at t
      exact t
    · rw [show takeIf (Covered p A c) c.len = 0 by simp [takeIf,ok]]
      exact sumPos p.labels nf
  rw [Cross.swap] at sub
  have cols : tot p.labels (fun e => tot cs (fun c => f c e)) ≤
      tot p.labels (fun e => takeIf (Receives p A e) (400*p.be e)) := by
    apply Cross.mono
    intro e me
    by_cases re : Receives p A e
    · have pe := pos e me
      have t := h.pack (fun c => Receives p A e ∧ Band p A c.y e)
        (p.f A e - 200*p.be e) (p.f A e + 200*p.be e) (by grind) (by
          intro c mc hc
          exact bandOnCell p h cuts mc me hc.2)
      rw [show takeIf (Receives p A e) (400*p.be e) = 400*p.be e by simp [takeIf,re]]
      unfold f
      grind
    · rw [Cross.zero cs (fun c _ => by simp [f,takeIf,re])]
      simp [takeIf,re]
  exact le_trans sub cols

theorem sharedUnion (law : Laws p) (marks : List M) (cells : M → List (Cell R))
    (nd : marks.Nodup) (pos : ∀ e ∈ p.labels, 0 ≤ p.be e)
    (part : ∀ A ∈ marks, ∃ u, Chain u (p.target A) (cells A))
    (cuts : ∀ A ∈ marks, Refined p A (cells A)) :
    tot marks (fun A => unionLen p A (cells A)) ≤ 400 * tot p.labels p.be := by
  have rows := Cross.mono marks (fun A m =>
    unionBound p A (part A m).choose_spec (cuts A m) pos)
  rw [Cross.swap] at rows
  have cols : tot p.labels (fun e => tot marks
      (fun A => takeIf (Receives p A e) (400*p.be e))) ≤ 400 * tot p.labels p.be := by
    rw [← Cross.times]
    apply Cross.mono
    intro e me
    have pe := pos e me
    apply Cross.payOnce marks _ _ (by grind) nd
    · intro A _
      unfold takeIf; split <;> grind
    · intro A _ C _ ha hc
      by_cases ra : Receives p A e
      · by_cases rc : Receives p C e
        · exact Transfer.exclusive p law ra rc
        · simp [takeIf,rc] at hc
      · simp [takeIf,ra] at ha
  exact le_trans rows cols


/-- At the sample on an overlapping post-visit segment we have only
the small mark, the two projected comparisons and the surviving first
part of the bridge (700–709). No receiver, band cover or payment is input. -/
def OverlapAt (A : M) (y : R) : Prop :=
  ∃ B, p.b B < p.b A ∧ p.birth A ≤ p.birth B ∧
    p.f A (p.uses B) ≤ y + 67*p.b B ∧ y ≤ p.f A (p.uses B) + 67*p.b B ∧
    ∀ v, p.birth A ≤ p.birth v → p.birth v ≤ p.birth B →
      ∃ s, p.covers s v ∧ p.bs s ≤ p.b A ∧
        p.err s v (p.uses B) ≤ p.width A + 67*p.b B

theorem coveredOfOverlap (law : Laws p) {A : M} {c : Cell R}
    (top : c.y ≤ p.target A) (o : OverlapAt p A c.y) : Covered p A c := by
  obtain ⟨B,sm,ord,l,r,first⟩ := o
  obtain ⟨e,me,recv,band,_⟩ := Transfer.payOverlap p law top sm ord l r first
  exact ⟨e,me,recv,band⟩

/-- One and the same receiving label covers the whole nondirect cell.
This statement does not require an overlap witness away from the sample. -/
theorem wholeCell (law : Laws p) {A : M} {cell : Cell R}
    (h : Chain a (p.target A) cs) (cuts : Refined p A cs) (mc : cell ∈ cs)
    (o : OverlapAt p A cell.y) :
    ∃ e ∈ p.labels, Receives p A e ∧
      ∀ y, cell.lo ≤ y → y ≤ cell.hi → Band p A y e := by
  have inside := h.props.2.2.2 cell mc
  obtain ⟨e,me,re,band⟩ := coveredOfOverlap p law (c := cell) (by grind) o
  have both := bandOnCell p h cuts mc me band
  refine ⟨e,me,re,?_⟩
  intro y lo hi
  unfold Band
  grind

noncomputable def directLen (cs : List (Cell R)) (d : Cell R → Prop) :=
  tot cs (fun c => takeIf (d c) c.len)

/-- Each witness may have its own direct cells. The other term depends
only on A and its one common partition. -/
theorem witness (law : Laws p) {A : M} (d : Cell R → Prop)
    (h : Chain a (p.target A) cs) (start : 4*a = p.target A)
    (over : ∀ c ∈ cs, ¬ d c → OverlapAt p A c.y) :
    3*p.target A ≤ 4 * (directLen cs d + unionLen p A cs) := by
  have cover : tot cs Cell.len ≤ directLen cs d + unionLen p A cs := by
    unfold directLen unionLen
    rw [← Cross.plus]
    apply Cross.mono
    intro c mc
    have bounds := h.props.2.2.2 c mc
    have nn : 0 ≤ c.len := by unfold Cell.len; grind
    by_cases yes : d c
    · have pp := posTake (P := Covered p A c) nn
      rw [show takeIf (d c) c.len = c.len by simp [takeIf,yes]]
      grind
    · have hc := coveredOfOverlap p law (A := A) (c := c) (by grind) (over c mc yes)
      simp [takeIf,yes,hc]; grind
  rw [h.props.2.1] at cover
  grind

/-- Count actual surviving witnesses in the coefficient ring. -/
def countR (xs : List I) : R := tot xs (fun _ => (1:R))

theorem constSum (xs : List I) (v : R) :
    tot xs (fun _ => v) = countR xs * v := by
  unfold countR
  induction xs with
  | nil => rw [Cross.nil,Cross.nil]; grind
  | cons x l ih => rw [Cross.cons,Cross.cons]; grind

/-- Multiply through by the actual witness count n_A.  This is the exact
average, before relaxing n_A to U/2.  The union costs n_A copies here
on the same footing as n_A copies of the full height. -/
theorem exactAverage (law : Laws p) {A : M} (rows : List I)
    (d : I → Cell R → Prop) (h : Chain a (p.target A) cs)
    (start : 4*a = p.target A)
    (over : ∀ i ∈ rows, ∀ c ∈ cs, ¬ d i c → OverlapAt p A c.y) :
    countR rows * (3*p.target A - 4*unionLen p A cs) ≤
       4 * tot rows (fun i => directLen cs (d i)) := by
  have q : ∀ i ∈ rows, 3*p.target A - 4*unionLen p A cs ≤ 4*directLen cs (d i) := by
    intro i mi
    have := witness p law (d i) h start (over i mi)
    grind
  have t := Cross.mono rows q
  rw [constSum,Cross.times] at t
  exact t

/-- The sign split matters if the common union extends beyond the
height window. No inverse of a variable witness count is required. -/
theorem average (law : Laws p) {A : M} (rows : List I)
    (d : I → Cell R → Prop) (h : Chain a (p.target A) cs)
    (start : 4*a = p.target A) {U : R} (pu : 0 ≤ U)
    (many : U ≤ 2 * countR rows)
    (over : ∀ i ∈ rows, ∀ c ∈ cs, ¬ d i c → OverlapAt p A c.y) :
    3*U*p.target A ≤ 8 * tot rows (fun i => directLen cs (d i))
       + 4*U*unionLen p A cs := by
  have t := exactAverage p law rows d h start over
  by_cases hp : 0 ≤ 3*p.target A - 4*unionLen p A cs
  · have := OrderedRing.mul_le_mul_of_nonneg_right many hp
    grind
  · have m := OrderedRing.mul_le_mul_of_nonneg_left
      (show 3*p.target A - 4*unionLen p A cs ≤ 0 by grind) pu
    have nn : 0 ≤ tot rows (fun i => directLen cs (d i)) := by
      apply sumPos
      intro i _
      apply sumPos
      intro c mc
      have hc := h.props.2.2.2 c mc
      apply posTake
      unfold Cell.len
      grind
    grind
#print axioms coveredOfOverlap
#print axioms wholeCell
#print axioms sharedUnion
#print axioms exactAverage
#print axioms average


/-- A nested finite sum can charge one parent slot at most once. -/
theorem restrictSlot (xs : List I) (nd : xs.Nodup) (P : I → Prop) (Q : Prop)
    {v : R} (pos : 0 ≤ v) (sub : ∀ x, P x → Q)
    (uniq : ∀ x y, P x → P y → x = y) :
    tot xs (fun x => takeIf (P x) v) ≤ takeIf Q v := by
  by_cases hq : Q
  · rw [show takeIf Q v = v by simp [takeIf,hq]]
    apply Cross.payOnce xs _ _ pos nd
    · intro x _
      unfold takeIf; split <;> grind
    · intro x _ y _ hx hy
      apply uniq x y
      · by_cases px : P x
        · exact px
        · simp [takeIf,px] at hx
      · by_cases py : P y
        · exact py
        · simp [takeIf,py] at hy
  · rw [Cross.zero xs (fun x _ => by
          have pn : ¬ P x := fun p' => hq (sub x p')
          simp [takeIf,pn])]
    simp [takeIf,hq]

/-- One residue. A spatial atom is a subinterval of assigned length on
one physical row. Subdivide at presence changes and preimages of the
height cell boundaries on first-hit pieces. -/
structure Slice (R : Type) where
  Mark : Type
  Label : Type
  Segment : Type
  Row : Type
  Atom : Type
  plan : Plan R Mark Label Segment
  marks : List Mark
  rows : Mark → List Row
  start : Mark → R
  cells : Mark → List (Cell R)
  direct : Mark → Row → Cell R → Prop
  atoms : List Atom
  size : Atom → R
  row : Atom → Row
  atCell : Mark → Atom → Cell R
  present : Mark → Atom → Prop

namespace Slice
variable (s : Slice R)

def least (A : s.Mark) (x : s.Atom) : Prop :=
  s.present A x ∧ ∀ B, s.present B x → s.plan.b A ≤ s.plan.b B

def onRow (A : s.Mark) (l : s.Row) (x : s.Atom) : Prop :=
  s.least A x ∧ s.row x = l

def slot (A : s.Mark) (l : s.Row) (c : Cell R) (x : s.Atom) : Prop :=
  s.onRow A l x ∧ s.atCell A x = c

noncomputable def capacity (A : s.Mark) (l : s.Row) (c : Cell R) :=
  tot s.atoms (fun x => takeIf (s.slot A l c x) (s.size x))

noncomputable def directCost (A : s.Mark) :=
  tot (s.rows A) (fun l => directLen (s.cells A) (s.direct A l))

/-- A finite part of the first-hit path of one witness, listed in time
order. Each successive rise is bounded by the length of that particular
spatial atom. Idle pieces may be omitted. -/
inductive Run (A : s.Mark) (l : s.Row) (c : Cell R) :
    R → R → List s.Atom → Prop where
  | nil (a : R) : Run A l c a a []
  | step {x : s.Atom} {xs : List s.Atom} {u v w : R} :
      s.slot A l c x → v-u ≤ s.size x →
      Run A l c v w xs → Run A l c u w (x::xs)

theorem runBound {A : s.Mark} {l : s.Row} {c : Cell R}
    {u v : R} {xs : List s.Atom} (run : s.Run A l c u v xs) :
    v-u ≤ tot xs (fun x => takeIf (s.slot A l c x) (s.size x)) := by
  induction run with
  | nil => rw [Cross.nil]; grind
  | @step x xs u v w ok lip rest ih =>
    rw [Cross.cons,show takeIf (s.slot A l c x) (s.size x) = s.size x by simp [takeIf,ok]]
    grind

theorem subSum {xs ys : List I} (f : I → R) (sub : xs.Sublist ys)
    (pos : ∀ x ∈ ys, 0 ≤ f x) : tot xs f ≤ tot ys f := by
  induction sub with
  | slnil => rw [Cross.nil]; grind
  | cons a _ ih =>
    have pa := pos a List.mem_cons_self
    have rest := ih (fun x m => pos x (List.mem_cons_of_mem _ m))
    rw [Cross.cons]
    grind
  | cons_cons a _ ih =>
    have rest := ih (fun x m => pos x (List.mem_cons_of_mem _ m))
    rw [Cross.cons,Cross.cons]
    grind

theorem cellBound (nonneg : ∀ x ∈ s.atoms, 0 ≤ s.size x)
    {A : s.Mark} {l : s.Row} {c : Cell R}
    (realize : ∃ xs, xs.Sublist s.atoms ∧ s.Run A l c c.lo c.hi xs) :
    c.len ≤ s.capacity A l c := by
  obtain ⟨xs,sub,run⟩ := realize
  apply le_trans (s.runBound run)
  exact subSum _ sub (fun x m => posTake (nonneg x m))

/-- Local geometric input. In particular the last two fields are the
first-hit Lipschitz bound on ONE direct cell and the smaller segment at
ONE interior sample, not a sum over witnesses or a label budget. -/
structure Valid (U r L : R) : Prop where
  laws : Laws s.plan
  marksOnce : s.marks.Nodup
  labelsOnce : s.plan.labels.Nodup
  rowsOnce : ∀ A ∈ s.marks, (s.rows A).Nodup
  atomsOnce : s.atoms.Nodup
  nonneg : ∀ x ∈ s.atoms, 0 ≤ s.size x
  length : tot s.atoms s.size ≤ L
  sep : ∀ x ∈ s.atoms, ∀ A B, s.present A x → s.present B x →
    s.plan.b A = s.plan.b B → A = B
  labelPos : ∀ e ∈ s.plan.labels, 0 ≤ s.plan.be e
  many : ∀ A ∈ s.marks, U ≤ 2 * countR (s.rows A)
  rate : ∀ A ∈ s.marks, s.plan.target A = r * s.plan.b A
  startEq : ∀ A ∈ s.marks, 4*s.start A = s.plan.target A
  part : ∀ A ∈ s.marks, Chain (s.start A) (s.plan.target A) (s.cells A)
  cut : ∀ A ∈ s.marks, Refined s.plan A (s.cells A)
  path : ∀ A ∈ s.marks, ∀ l ∈ s.rows A, ∀ c ∈ s.cells A,
    s.direct A l c → ∃ xs, xs.Sublist s.atoms ∧ s.Run A l c c.lo c.hi xs
  overlap : ∀ A ∈ s.marks, ∀ l ∈ s.rows A, ∀ c ∈ s.cells A,
    ¬ s.direct A l c → OverlapAt s.plan A c.y

variable {U r L : R}
theorem directRow (h : s.Valid U r L) {A : s.Mark} (m : A ∈ s.marks)
    {l : s.Row} (ml : l ∈ s.rows A) :
    directLen (s.cells A) (s.direct A l) ≤
      tot s.atoms (fun x => takeIf (s.onRow A l x) (s.size x)) := by
  have cmp : directLen (s.cells A) (s.direct A l) ≤
      tot (s.cells A) (s.capacity A l) := by
    apply Cross.mono
    intro c mc
    by_cases d : s.direct A l c
    · rw [show takeIf (s.direct A l c) c.len = c.len by simp [takeIf,d]]
      exact s.cellBound h.nonneg (h.path A m l ml c mc d)
    · rw [show takeIf (s.direct A l c) c.len = 0 by simp [takeIf,d]]
      exact sumPos s.atoms (fun x hx => posTake (h.nonneg x hx))
  unfold capacity at cmp
  rw [Cross.swap] at cmp
  apply le_trans cmp
  apply Cross.mono
  intro x hx
  exact restrictSlot _ (h.part A m).props.2.2.1 (fun c => s.slot A l c x)
    (s.onRow A l x) (h.nonneg x hx) (fun _ hc => hc.1)
    (fun _ _ hc hd => hc.2.symm.trans hd.2)

theorem directMark (h : s.Valid U r L) {A : s.Mark} (m : A ∈ s.marks) :
    s.directCost A ≤ tot s.atoms (fun x => takeIf (s.least A x) (s.size x)) := by
  have cmp := Cross.mono (s.rows A) (fun _ hl => s.directRow h m hl)
  rw [Cross.swap] at cmp
  apply le_trans cmp
  apply Cross.mono
  intro x hx
  exact restrictSlot _ (h.rowsOnce A m) (fun l => s.onRow A l x)
    (s.least A x) (h.nonneg x hx) (fun _ hl => hl.1)
    (fun _ _ hl hk => hl.2.symm.trans hk.2)

/-- Direct arclength cannot be reused within a residue: first by
different cells, then rows, then different minimal scales/marks. -/
theorem directOnce (h : s.Valid U r L) : tot s.marks s.directCost ≤ L := by
  have cmp := Cross.mono s.marks (fun _ m => s.directMark h m)
  rw [Cross.swap] at cmp
  apply le_trans cmp
  apply le_trans _ h.length
  apply Cross.mono
  intro x hx
  have t := restrictSlot s.marks h.marksOnce (fun A => s.least A x)
    True (h.nonneg x hx) (fun _ _ => trivial) (by
      intro A B ha hb
      have ab := ha.2 B hb.1
      have ba := hb.2 A ha.1
      exact h.sep x hx A B ha.1 hb.1 (by grind))
  simpa [takeIf] using t

def mass := tot s.marks s.plan.b
def price := tot s.plan.labels s.plan.be

/-- One class with denominators cleared.  In particular, no factor U
or number of witnesses multiplies the label term after division by 4U. -/
theorem oneClass (h : s.Valid U r L) (pu : 0 ≤ U) :
    3*r*U*s.mass ≤ 8*L + 1600*U*s.price := by
  have per : ∀ A ∈ s.marks, (3*r*U)*s.plan.b A ≤
      8*s.directCost A + (4*U)*unionLen s.plan A (s.cells A) := by
    intro A m
    have q := average s.plan h.laws (s.rows A) (s.direct A) (h.part A m)
      (h.startEq A m) pu (h.many A m) (h.overlap A m)
    rw [h.rate A m] at q
    unfold directCost
    grind
  have cmp := Cross.mono s.marks per
  rw [Cross.times,Cross.plus,Cross.times,Cross.times] at cmp
  have one := s.directOnce h
  have labels := sharedUnion s.plan h.laws s.marks s.cells h.marksOnce
    h.labelPos (fun A m => ⟨s.start A,h.part A m⟩) h.cut
  have scale := OrderedRing.mul_le_mul_of_nonneg_left labels pu
  unfold mass price
  grind
end Slice
#print axioms Slice.cellBound
#print axioms Slice.directOnce
#print axioms Slice.oneClass


/-- Summing over residue classes replicates row length, not label price. -/
theorem sumClasses (is : List I) (s : I → Slice R) {U r L g : R}
    (valid : ∀ i ∈ is, (s i).Valid U r L) (pu : 0 ≤ U) (pl : 0 ≤ L)
    (classes : countR is ≤ 512*g) :
    3*r*U*tot is (fun i => (s i).mass) ≤
      4096*g*L + 1600*U*tot is (fun i => (s i).price) := by
  have t := Cross.mono is (fun i hi => (s i).oneClass (valid i hi) pu)
  rw [Cross.times,Cross.plus,constSum,Cross.times] at t
  have bound := OrderedRing.mul_le_mul_of_nonneg_right classes pl
  grind

/-- Q condition (650), H' = 100 c0. We permit equality. -/
structure Params (U r g T c F Q : R) : Prop where
  u : 1 ≤ U
  radius : 2^78 * r = 1
  gpos : 1 ≤ g
  rows : 0 ≤ T
  mult : 0 ≤ c
  overlap : 0 ≤ F
  qpos : 0 < Q
  gap : 10000000 * 2^78 * (1+T) * (1+F) * (1+101*c) ≤ Q

variable {U r g T c F Q Z L Y V B : R}

theorem margin (h : Params U r g T c F Q) (pz : 0 ≤ Z) :
    12*T*c*Z + 3200*2^78*U*T*F*Z ≤ Q*U*Z := by
  have pt := h.rows
  have pc := h.mult
  have pf := h.overlap
  have ptf := OrderedRing.mul_nonneg pt pf
  have ptc := OrderedRing.mul_nonneg pt pc
  have pfc := OrderedRing.mul_nonneg pf pc
  have ptfc := OrderedRing.mul_nonneg ptf pc
  have huge := h.gap
  have q1 : 24*T*c ≤ Q := by grind
  have q2 : 6400*2^78*T*F ≤ Q := by grind
  have pu := h.u
  have pq := h.qpos
  have t1 := OrderedRing.mul_le_mul_of_nonneg_right q1 pz
  have t2 := OrderedRing.mul_le_mul_of_nonneg_right q2
    (OrderedRing.mul_nonneg (show 0 ≤ U by grind) pz)
  have t3 := OrderedRing.mul_le_mul_of_nonneg_right pu
    (OrderedRing.mul_nonneg (show 0 ≤ Q by grind) pz)
  grind

/-- Algebra of (731–735). V is surviving mass, B is total price of
nonempty split copies. Drop and split inputs will be derived below. -/
theorem absorb (h : Params U r g T c F Q)
    (pz : 0 ≤ Z) (pl : 0 ≤ L) (py : 0 ≤ Y)
    (live : 3*r*U*V ≤ 4096*g*L + 1600*U*B)
    (drop : Q*U*(Z-V) ≤ 2*Q*L + 4*T*c*Z)
    (split : Q*(B-Y) ≤ 2*T*F*Z) :
    U*Z ≤ 2^92 * (g*L + U*Y) := by
  have m := margin h pz
  have pu := h.u
  have pq := h.qpos
  have pg := h.gpos
  have rr := h.radius
  have pt : 0 ≤ 2^78*Q := OrderedRing.mul_nonneg (by grind) (by grind)
  have t := OrderedRing.mul_le_mul_of_nonneg_left live pt
  have f := OrderedRing.mul_le_mul_of_nonneg_left split
    (show 0 ≤ 1600*2^78*U from OrderedRing.mul_nonneg (by grind) (by grind))
  have eq : 2^78 * Q * (3*r*U*V) = 3*Q*U*V := by
    rw [show 2^78 * Q * (3*r*U*V) = (2^78*r)*(3*Q*U*V) by grind,rr]
    grind
  rw [eq] at t
  have pre : 2*Q*U*Z ≤ 6*Q*L + 2^90*Q*g*L + 1600*2^78*Q*U*Y := by
    grind
  have after : 2*U*Z ≤ 6*L + 2^90*g*L + 1600*2^78*U*Y := by
    by_cases bad : 6*L + 2^90*g*L + 1600*2^78*U*Y < 2*U*Z
    · have := OrderedRing.mul_lt_mul_of_pos_left bad pq
      grind
    · grind
  have hl := OrderedRing.mul_le_mul_of_nonneg_right pg pl
  have hy := OrderedRing.mul_nonneg (show 0 ≤ U by grind) py
  grind

#print axioms sumClasses
#print axioms absorb


/-- Inputs before deletion. hidden A counts the witnesses removed in the
excursion step. removed C A counts the additional deletions of A at C's
birth. Credit a deletion to its first cause. -/
structure Initial (R : Type) where
  Mark : Type
  Label : Type
  marks : List Mark
  labels : List Label
  b : Mark → R
  be : Label → R
  hidden : Mark → R
  removed : Mark → Mark → R

namespace Initial
variable (t : Initial R)

def mass := tot t.marks t.b
def price := tot t.labels t.be
def lost (A : t.Mark) := t.hidden A + tot t.marks (fun C => t.removed C A)
def cutCost (C : t.Mark) := tot t.marks (fun A => t.b A * t.removed C A)
noncomputable def survived (U : R) (A : t.Mark) :=
  takeIf (2*t.lost A ≤ U) (t.b A)

/-- A nonempty split label retains its parent and either uses the
parent's single original copy (none) or is charged to a cut (some C).
No fabricated equality between pre- and post-trimming sums. -/
structure Links (s : I → Slice R) where
  orig : ∀ i, (s i).Mark → t.Mark
  parent : ∀ i, (s i).Label → t.Label
  source : ∀ i, (s i).Label → Option t.Mark
  home : t.Label → I

variable {s : I → Slice R} (k : t.Links s)

noncomputable def extra (is : List I) (C : t.Mark) :=
  tot is (fun i => tot (s i).plan.labels (fun d =>
    takeIf (k.source i d = some C) ((s i).plan.be d)))

/-- At a cut, form a decreasing list of affected small scales. At each
scale give counts on inspected rows, not the total cost of that scale.
The next admissible upper bound is at most half the current scaled size.
The parameter top is measured in units of Q times the small scales, so
we never require that division by 2 or Q is defined. -/
inductive Layers (Q T cap : R) : R → R → Prop where
  | empty {top : R} : 0 ≤ top → Layers Q T cap top 0
  | step {top b next rest : R} {counts : List R} :
      0 ≤ b → Q*b ≤ top → 2*next ≤ Q*b →
      countR counts ≤ T → (∀ n ∈ counts, 0 ≤ n ∧ n ≤ cap) →
      Layers Q T cap next rest →
      Layers Q T cap top (tot counts (fun n => b*n) + rest)

theorem series {cap top cost : R} (pq : 0 ≤ Q) (pt : 0 ≤ T) (pc : 0 ≤ cap)
    (layers : Layers Q T cap top cost) : Q*cost ≤ (2*T*cap)*top := by
  have p := OrderedRing.mul_nonneg pt pc
  induction layers with
  | empty h =>
    have n := OrderedRing.mul_nonneg p h
    grind
  | @step top b next rest counts pb fit half num limit tail ih =>
    have row := Cross.mono counts (f := fun n => n) (g := fun _ => cap)
      (fun n m => (limit n m).2)
    rw [constSum] at row
    have pop := OrderedRing.mul_le_mul_of_nonneg_right num pc
    have mass := OrderedRing.mul_le_mul_of_nonneg_left
      (show tot counts (fun n => n) ≤ T*cap by grind) (OrderedRing.mul_nonneg pq pb)
    have a := OrderedRing.mul_le_mul_of_nonneg_left fit p
    have b' := OrderedRing.mul_le_mul_of_nonneg_left half p
    rw [Cross.times]
    grind
#print axioms series

/-- The geometric inputs still needed: excursion estimate and per-row
counts by scale at each cut.
All deletion and split tests use the same input mark list. -/
structure Cuts (is : List I) (U L T c F Q : R) : Prop where
  marksOnce : t.marks.Nodup
  classesOnce : is.Nodup
  scalePos : ∀ A ∈ t.marks, 0 ≤ t.b A
  labelPos : ∀ e ∈ t.labels, 0 ≤ t.be e
  lostPos : ∀ A ∈ t.marks, 0 ≤ t.lost A
  excursion : tot t.marks (fun A => t.b A * t.hidden A) ≤ L
  rowsPos : 0 ≤ T
  cPos : 0 ≤ c
  fPos : 0 ≤ F
  atBirth : ∀ C ∈ t.marks, Layers Q T c (t.b C) (t.cutCost C)
  newCopies : ∀ C ∈ t.marks, Layers Q T F (t.b C) (t.extra k is C)
  retain : ∀ A ∈ t.marks, 2*t.lost A ≤ U →
    ∃ i ∈ is, ∃ B ∈ (s i).marks, k.orig i B = A ∧ (s i).plan.b B = t.b A
  old : ∀ i ∈ is, ∀ d ∈ (s i).plan.labels,
    k.parent i d ∈ t.labels ∧ (s i).plan.be d = t.be (k.parent i d) ∧
    k.home (k.parent i d) = i
  sourceMem : ∀ i ∈ is, ∀ d ∈ (s i).plan.labels, ∀ C,
    k.source i d = some C → C ∈ t.marks
  baseUnique : ∀ i ∈ is, ∀ d ∈ (s i).plan.labels, ∀ e ∈ (s i).plan.labels,
    k.source i d = none → k.source i e = none → k.parent i d = k.parent i e → d = e

variable {is : List I}

theorem lossSum (h : t.Cuts k is U L T c F Q) (pq : 0 ≤ Q) :
    Q * tot t.marks (fun A => t.b A * t.lost A) ≤ Q*L + 2*T*c*t.mass := by
  have part : tot t.marks (fun A => t.b A * t.lost A) =
      tot t.marks (fun A => t.b A * t.hidden A) + tot t.marks t.cutCost := by
    unfold cutCost
    rw [Cross.swap t.marks t.marks,← Cross.plus]
    apply congrArg (tot t.marks)
    funext A
    unfold lost
    rw [Cross.times]
    grind
  have exc := OrderedRing.mul_le_mul_of_nonneg_left h.excursion pq
  have cut := Cross.mono t.marks (fun C m => series pq h.rowsPos h.cPos (h.atBirth C m))
  rw [Cross.times,Cross.times] at cut
  rw [part]
  unfold mass
  grind

/-- A surviving input mark is paid by a corresponding actual mark.
No two different input marks can charge the same such occurrence. -/
theorem survivors (h : t.Cuts k is U L T c F Q)
    (val : ∀ i ∈ is, (s i).Valid U r L) :
    tot t.marks (t.survived U) ≤ tot is (fun i => (s i).mass) := by
  let f := fun (A : t.Mark) (i : I) (B : (s i).Mark) =>
    takeIf (k.orig i B = A) ((s i).plan.b B)
  have pos : ∀ A i, i ∈ is → ∀ B ∈ (s i).marks, 0 ≤ f A i B := by
    intro A i mi B _
    have := (val i mi).laws.pos B
    exact posTake (by grind)
  have cmp : tot t.marks (t.survived U) ≤
      tot t.marks (fun A => tot is (fun i => tot (s i).marks (f A i))) := by
    apply Cross.mono
    intro A m
    have ne := fun i (mi : i ∈ is) => sumPos (s i).marks (pos A i mi)
    by_cases keep : 2*t.lost A ≤ U
    · obtain ⟨i,mi,B,mb,orig,sz⟩ := h.retain A m keep
      have low := oneTerm (s i).marks (pos A i mi) mb
      have high := oneTerm is ne mi
      have eq : f A i B = t.survived U A := by simp [f,orig,sz,survived,takeIf,keep]
      rw [eq] at low
      exact le_trans low high
    · rw [show t.survived U A = 0 by simp [survived,takeIf,keep]]
      exact sumPos is ne
  rw [Cross.swap] at cmp
  apply le_trans cmp
  apply Cross.mono
  intro i mi
  rw [Cross.swap]
  apply Cross.mono
  intro B _
  have hp := (val i mi).laws.pos B
  have q := restrictSlot t.marks h.marksOnce (fun A => k.orig i B = A)
    True (show 0 ≤ (s i).plan.b B by grind) (fun _ _ => trivial)
    (fun _ _ a' b' => a'.symm.trans b')
  simpa [takeIf,f] using q

theorem dropBound (h : t.Cuts k is U L T c F Q)
    (val : ∀ i ∈ is, (s i).Valid U r L) (pu : 0 ≤ U) (pq : 0 ≤ Q) :
    Q*U*(t.mass - tot is (fun i => (s i).mass)) ≤ 2*Q*L + 4*T*c*t.mass := by
  have mark : ∀ A ∈ t.marks, U*t.b A ≤
      U*t.survived U A + 2*(t.b A*t.lost A) := by
    intro A m
    have pb := h.scalePos A m
    by_cases keep : 2*t.lost A ≤ U
    · have pos := OrderedRing.mul_nonneg pb (h.lostPos A m)
      rw [show t.survived U A = t.b A by simp [survived,takeIf,keep]]
      grind
    · have bound := OrderedRing.mul_le_mul_of_nonneg_right
        (show U ≤ 2*t.lost A by grind) pb
      rw [show t.survived U A = 0 by simp [survived,takeIf,keep]]
      grind
  have cmp := Cross.mono t.marks mark
  rw [Cross.times,Cross.plus,Cross.times,Cross.times] at cmp
  have m := OrderedRing.mul_le_mul_of_nonneg_left cmp pq
  have surv := OrderedRing.mul_le_mul_of_nonneg_left (t.survivors k h val)
    (OrderedRing.mul_nonneg pq pu)
  have loss := t.lossSum k h pq
  unfold mass at *
  grind
#print axioms dropBound


noncomputable def base (e : t.Label) (i : I) :=
  tot (s i).plan.labels (fun d => takeIf
    (k.source i d = none ∧ k.parent i d = e) ((s i).plan.be d))

/-- Within its scale residue, the base (unsplit) ticket of an original
label can be used by at most one of its nonempty descendants. -/
theorem baseResidue (h : t.Cuts k is U L T c F Q)
    (val : ∀ i ∈ is, (s i).Valid U r L) {e : t.Label} (me : e ∈ t.labels)
    {i : I} (mi : i ∈ is) :
    t.base k e i ≤ takeIf (k.home e = i) (t.be e) := by
  have pe := h.labelPos e me
  by_cases home : k.home e = i
  · rw [show takeIf (k.home e = i) (t.be e) = t.be e by simp [takeIf,home]]
    apply Cross.payOnce _ _ _ pe (val i mi).labelsOnce
    · intro d md
      have old := h.old i mi d md
      unfold takeIf; split <;> grind
    · intro d md f mf nd nf
      have hd : k.source i d = none ∧ k.parent i d = e := by
        by_cases a' : k.source i d = none ∧ k.parent i d = e
        · exact a'
        · simp [takeIf,a'] at nd
      have hf : k.source i f = none ∧ k.parent i f = e := by
        by_cases a' : k.source i f = none ∧ k.parent i f = e
        · exact a'
        · simp [takeIf,a'] at nf
      exact h.baseUnique i mi d md f mf hd.1 hf.1 (hd.2.trans hf.2.symm)
  · unfold base
    rw [Cross.zero _ (fun d md => by
      have old := h.old i mi d md
      have ne : k.parent i d ≠ e := by grind
      simp [takeIf,ne])]
    simp [takeIf,home]

theorem bases (h : t.Cuts k is U L T c F Q)
    (val : ∀ i ∈ is, (s i).Valid U r L) :
    tot is (fun i => tot t.labels (fun e => t.base k e i)) ≤ t.price := by
  rw [Cross.swap]
  apply Cross.mono
  intro e me
  have cmp := Cross.mono is (fun _ mi => t.baseResidue k h val me mi)
  have cap := restrictSlot is h.classesOnce (fun i => k.home e = i) True
    (h.labelPos e me) (fun _ _ => trivial) (fun _ _ p' q' => p'.symm.trans q')
  apply le_trans cmp
  simpa [takeIf] using cap

/-- A split copy has exactly one source. The cost of a cut is charged
only to its own birth, regardless of how many marks use the new copy. -/
theorem splitBound (h : t.Cuts k is U L T c F Q)
    (val : ∀ i ∈ is, (s i).Valid U r L) (pq : 0 ≤ Q) :
    Q*(tot is (fun i => (s i).price) - t.price) ≤ 2*T*F*t.mass := by
  let inc := fun i (C : t.Mark) => tot (s i).plan.labels (fun d =>
    takeIf (k.source i d = some C) ((s i).plan.be d))
  have per : ∀ i ∈ is, (s i).price ≤
      tot t.labels (fun e => t.base k e i) + tot t.marks (inc i) := by
    intro i mi
    unfold base inc
    rw [Cross.swap t.labels,Cross.swap t.marks,← Cross.plus]
    apply Cross.mono
    intro d md
    have pos := (val i mi).labelPos d md
    have old := h.old i mi d md
    let f := fun e => takeIf (k.source i d = none ∧ k.parent i d = e) ((s i).plan.be d)
    let g' := fun C => takeIf (k.source i d = some C) ((s i).plan.be d)
    have pf : ∀ e ∈ t.labels, 0 ≤ f e := fun _ _ => posTake pos
    have pg : ∀ C ∈ t.marks, 0 ≤ g' C := fun _ _ => posTake pos
    change (s i).plan.be d ≤ tot t.labels f + tot t.marks g'
    cases eq : k.source i d with
    | none =>
      have cap := oneTerm t.labels pf old.1
      rw [show f (k.parent i d) = (s i).plan.be d by simp [f,takeIf,eq]] at cap
      have n := sumPos t.marks pg
      grind
    | some C =>
      have cap := oneTerm t.marks pg (h.sourceMem i mi d md C eq)
      rw [show g' C = (s i).plan.be d by simp [g',takeIf,eq]] at cap
      have n := sumPos t.labels pf
      grind
  have costs := Cross.mono is per
  rw [Cross.plus,Cross.swap is t.marks inc] at costs
  have all := Cross.mono t.marks (fun C m => series pq h.rowsPos h.fPos (h.newCopies C m))
  rw [Cross.times,Cross.times] at all
  have old := t.bases k h val
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left
    (show tot is (fun i => (s i).price) - t.price ≤ tot t.marks (t.extra k is) by
      unfold extra
      unfold inc at costs
      grind) pq
  exact le_trans scaled all

/-- Lemma 7 with all denominators cleared, for a finite first-hit
refinement and local geometric inputs (Valid, Cuts, Params). -/
theorem transferCleared (hp : Params U r g T c F Q)
    (h : t.Cuts k is U L T c F Q) (val : ∀ i ∈ is, (s i).Valid U r L)
    (pl : 0 ≤ L) (classes : countR is ≤ 512*g) :
    U*t.mass ≤ 2^92 * (g*L + U*t.price) := by
  have pu : 0 ≤ U := by have := hp.u; grind
  have pq : 0 ≤ Q := by have := hp.qpos; grind
  exact absorb hp (sumPos _ h.scalePos) pl (sumPos _ h.labelPos)
    (sumClasses is s val pu pl classes) (t.dropBound k h val pu pq)
    (t.splitBound k h val pq)

/-- Original form of line 611 when invU is an available inverse. -/
theorem transfer (hp : Params U r g T c F Q)
    (h : t.Cuts k is U L T c F Q) (val : ∀ i ∈ is, (s i).Valid U r L)
    (pl : 0 ≤ L) (classes : countR is ≤ 512*g)
    {invU : R} (inv : invU * U = 1) :
    t.mass ≤ 2^92 * (g*invU*L + t.price) := by
  have cleared := t.transferCleared k hp h val pl classes
  have pu := hp.u
  have pos : 0 < U := by grind
  have eq : U*(2^92 * (g*invU*L + t.price)) =
      2^92 * (g*L + U*t.price) := by
    rw [show U*(2^92 * (g*invU*L + t.price)) =
         2^92 * (g*(invU*U)*L + U*t.price) by grind, inv]
    grind
  by_cases rev : 2^92 * (g*invU*L + t.price) < t.mass
  · have := OrderedRing.mul_lt_mul_of_pos_left rev pos
    grind
  · grind

#print axioms splitBound
#print axioms transferCleared
#print axioms transfer
end Initial
end Height

