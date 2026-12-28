import Cross
import Packing
open Lean.Grind Std Cross
set_option maxHeartbeats 1400000

/- One coarse cell. The fine grid can be padded on the right by a
constant state with length zero. No division or density of the ring. -/
namespace Double
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {A : Type}

structure Grid (R : Type) where
  len : Nat → R
  F : Nat → R
  n : Nat

structure Valid (G : Grid R) : Prop where
  up : ∀ i, G.F (i+1) - G.F i ≤ G.len i
  down : ∀ i, G.F i - G.F (i+1) ≤ G.len i

def S (G : Grid R) : Nat → R
  | 0 => 0
  | i+1 => S G i + G.len i

def E (G : Grid R) (i : Nat) := S G i - (G.F i - G.F 0)
def fine (G : Grid R) := S G G.n
def coarse (G : Grid R) := G.F G.n - G.F 0

set_option linter.unusedSectionVars false in
theorem snoc (xs : List A) (f : A → R) (a : A) :
    tot (xs ++ [a]) f = tot xs f + f a := by
  induction xs with
  | nil => simp; grind
  | cons b xs ih => simp only [List.cons_append, cons, ih]; grind

theorem telescope (f : Nat → R) (n : Nat) :
    tot (List.range n) (fun i => f (i+1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [List.range_succ, snoc, ih]; grind

theorem fineTotal (G : Grid R) : tot (List.range G.n) G.len = fine G := by
  suffices ∀ k, tot (List.range k) G.len = S G k from this G.n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, snoc, ih, S]

variable {G : Grid R}

theorem block (h : Valid G) {i j : Nat} (ij : i ≤ j) :
    S G i ≤ S G j ∧ E G i ≤ E G j ∧
    E G j - E G i ≤ 2*(S G j - S G i) := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; grind
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i; grind
    have a := ih (by omega)
    have p := h.up j
    have q := h.down j
    unfold E at a ⊢
    rw [show S G (j+1) = S G j + G.len j from rfl]
    grind

theorem flat (h : Valid G) {i j : Nat} (same : S G i = S G j) :
    E G i = E G j := by
  rcases Nat.le_total i j with m | m
  · have := block h m; grind
  · have := block h m; grind

theorem liftLt (h : Valid G) {i j : Nat} (lt : S G i < S G j) : i < j := by
  by_cases r : j ≤ i
  · have := (block h r).1; grind
  · omega

theorem overlap (h : Valid G) {i j k l : Nat}
    (p : S G i < S G l) (q : S G k < S G j) : i < l ∧ k < j :=
  ⟨liftLt h p, liftLt h q⟩

theorem increase (h : Valid G) :
    0 ≤ fine G - coarse G ∧
    tot (List.range G.n) (fun i => E G (i+1) - E G i) = fine G - coarse G := by
  have t := (block h (Nat.zero_le G.n)).2.1
  rw [telescope]
  unfold fine coarse E at *
  rw [show S G 0 = 0 from rfl] at t ⊢
  grind

/-- A debit is the actual increment on a fine cell clipped to [u,v]. -/
def clip (u v i : Nat) := min v (max u i)
def debit (G : Grid R) (u v i : Nat) :=
  E G (clip u v (i+1)) - E G (clip u v i)

theorem debitTotal {u v : Nat} (p : u ≤ v) (q : v ≤ G.n) :
    tot (List.range G.n) (debit G u v) = E G v - E G u := by
  have t := telescope (fun i => E G (clip u v i)) G.n
  have top : clip u v G.n = v := by unfold clip; omega
  have bot : clip u v 0 = u := by unfold clip; omega
  change _ = E G (clip u v G.n) - E G (clip u v 0) at t
  rw [top, bot] at t
  exact t

theorem live (h : Valid G) {u v i : Nat} (p : debit G u v i ≠ 0) :
    S G u ≤ S G i ∧ S G i < S G (i+1) ∧ S G (i+1) ≤ S G v ∧
    debit G u v i = E G (i+1) - E G i := by
  have ne : clip u v (i+1) ≠ clip u v i := by
    intro eq; unfold debit at p; rw [eq] at p; grind
  unfold clip at ne
  have ui : u ≤ i := by omega
  have iv : i+1 ≤ v := by omega
  have eq : debit G u v i = E G (i+1) - E G i := by
    unfold debit
    rw [show clip u v (i+1) = i+1 by unfold clip; omega,
        show clip u v i = i by unfold clip; omega]
  refine ⟨(block h ui).1, ?_, (block h iv).1, eq⟩
  have a := block h (Nat.le_succ i)
  grind

/-- Disjoint interiors are required only in cumulative length.
No assumption on reuse of zero cells, uniqueness or ownership of debits. -/
theorem selected (h : Valid G) (xs : List A) (u v : A → Nat)
    (nd : xs.Nodup) (inside : ∀ a ∈ xs, u a ≤ v a ∧ v a ≤ G.n)
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b →
      S G (v a) ≤ S G (u b) ∨ S G (v b) ≤ S G (u a)) :
    tot xs (fun a => E G (v a) - E G (u a)) ≤ fine G - coarse G := by
  have main : tot xs (fun a => tot (List.range G.n) (debit G (u a) (v a)))
      ≤ tot (List.range G.n) (fun i => E G (i+1) - E G i) := by
    rw [swap]
    apply Cross.mono
    intro i _
    have pos : 0 ≤ E G (i+1) - E G i := by
      have := (block h (Nat.le_succ i)).2.1; grind
    apply payOnce xs _ _ pos nd
    · intro a _
      by_cases z : debit G (u a) (v a) i = 0
      · grind
      · have := live h z; grind
    · intro a ha b hb pa pb
      by_cases eq : a = b
      · exact eq
      have one := live h pa
      have two := live h pb
      have sep := apart a ha b hb eq
      grind
  rw [(increase h).2] at main
  have m := Cross.mono xs (f := fun a => E G (v a) - E G (u a))
    (g := fun a => tot (List.range G.n) (debit G (u a) (v a))) (by
      intro a ha
      rw [debitTotal (inside a ha).1 (inside a ha).2]; grind)
  grind
#print axioms selected



/- A monotone extension of E to the full length axis. At a plateau
use the last available sample. The extension needs no interpolation. -/
open Classical in
noncomputable def stairs (G : Grid R) : Nat → R → R
  | 0, _ => E G 0
  | k+1, x => if S G (k+1) ≤ x then E G (k+1) else stairs G k x

theorem stairsBound (h : Valid G) (x : R) (k : Nat) :
    stairs G k x ≤ E G k := by
  induction k with
  | zero => rw [stairs]; grind
  | succ k ih =>
    have := (block h (Nat.le_succ k)).2.1
    rw [stairs]; split <;> grind

theorem stairsMono (h : Valid G) (k : Nat) (x y : R) (xy : x ≤ y) :
    stairs G k x ≤ stairs G k y := by
  induction k with
  | zero => simp only [stairs]; grind
  | succ k ih =>
    have := (block h (Nat.le_succ k)).2.1
    have t := stairsBound h x k
    simp only [stairs]
    split <;> split <;> grind

theorem stairsAt (h : Valid G) {i k : Nat} (ik : i ≤ k) :
    stairs G k (S G i) = E G i := by
  induction k with
  | zero => rw [show i = 0 by omega, stairs]
  | succ k ih =>
    rw [stairs]
    split
    · have := (block h ik).1
      exact flat h (by grind)
    · by_cases eq : i = k+1
      · subst i; grind
      · exact ih (by omega)

#print axioms stairsAt

/- All prices are represented by terminal extensions. D t is the distance
of their projections to depth t. Cell minima may drop at the outer ends. -/
variable {X : Type}
structure View (X R : Type) where
  D : Nat → X → X → R
  row : Nat → X
  depth : Nat → Nat
  base : Nat
  last : Nat

structure Geometry (p : View X R) : Prop where
  refl : ∀ t x, p.D t x x = 0
  sym : ∀ t x y, p.D t x y = p.D t y x
  tri : ∀ t x y z, p.D t x z ≤ p.D t x y + p.D t y z
  proj : ∀ s t, s ≤ t → ∀ x y, p.D s x y ≤ p.D t x y
  low : ∀ i, p.base ≤ p.depth i

def grid (p : View X R) : Grid R where
  len i := p.D (p.depth i) (p.row i) (p.row (i+1))
  F i := p.D p.base (p.row 0) (p.row i)
  n := p.last

variable {p : View X R}

theorem validGrid (h : Geometry p) : Valid (grid p) := by
  constructor
  · intro i
    have a := h.tri p.base (p.row 0) (p.row i) (p.row (i+1))
    have b := h.proj _ _ (h.low i) (p.row i) (p.row (i+1))
    simp only [grid]; grind
  · intro i
    have a := h.tri p.base (p.row 0) (p.row (i+1)) (p.row i)
    have b := h.proj _ _ (h.low i) (p.row i) (p.row (i+1))
    have c := h.sym p.base (p.row i) (p.row (i+1))
    simp only [grid]; grind

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem coarseEq (h : Geometry p) :
    coarse (grid p) = p.D p.base (p.row 0) (p.row p.last) := by
  simp only [coarse, grid, h.refl]; grind

theorem path (h : Geometry p) {s i j : Nat} (ij : i ≤ j)
    (deep : ∀ k, i ≤ k → k < j → s ≤ p.depth k) :
    p.D s (p.row i) (p.row j) ≤ S (grid p) j - S (grid p) i := by
  induction j with
  | zero =>
    rw [show i = 0 by omega, h.refl]; grind
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i; rw [h.refl]; grind
    have old := ih (by omega) (fun k l r => deep k l (by omega))
    have t := h.tri s (p.row i) (p.row j) (p.row (j+1))
    have step : p.D s (p.row j) (p.row (j+1)) ≤ (grid p).len j :=
      h.proj _ _ (deep j (by omega) (by omega)) _ _
    rw [show S (grid p) (j+1) = S (grid p) j + (grid p).len j from rfl]
    grind

/-- Visits in time order. 'first' is marked on the left list, 'second'
on the right. The two prices need not be in birth order across visits. -/
structure Visit (X : Type) where
  lo : Nat
  hi : Nat
  birth : Nat
  first : X
  second : X

structure RoundTrip (p : View X R) (b err : R) (a : Visit X) : Prop where
  order : a.lo ≤ a.hi
  endOK : a.hi ≤ p.last
  before : p.base < a.birth
  deep : ∀ i, a.lo ≤ i → i < a.hi → a.birth ≤ p.depth i
  start : p.D a.birth a.first (p.row a.lo) ≤ err
  finish : p.D a.birth a.second (p.row a.hi) ≤ err
  gap : 2*b ≤ 25*p.D a.birth a.first a.second
  high : p.D a.birth a.first a.second ≤ 192*b
  gain : b ≤ 26624*(p.D a.birth a.first a.second -
                     p.D (a.birth-1) a.first a.second)

def arc (p : View X R) (a : Visit X) : Packing.Arc R :=
  ⟨S (grid p) a.lo, S (grid p) a.hi⟩

theorem triangle4 (h : Geometry p) (s : Nat) (a b c d : X) :
    p.D s a d ≤ p.D s a b + p.D s b c + p.D s d c := by
  have u := h.tri s a b d
  have v := h.tri s b c d
  have w := h.sym s c d
  grind

variable {b d err : R} {a : Visit X}

theorem tripBounds (h : Geometry p) (t : RoundTrip p b err a) :
    p.D a.birth a.first a.second ≤
        S (grid p) a.hi - S (grid p) a.lo + 2*err ∧
    (grid p).F a.hi - (grid p).F a.lo ≤
        p.D (a.birth-1) a.first a.second + 2*err := by
  have l := t.start
  have r := t.finish
  constructor
  · have tri := triangle4 h a.birth a.first (p.row a.lo) (p.row a.hi) a.second
    have walk := path h t.order t.deep
    grind
  · have f := h.tri p.base (p.row 0) (p.row a.lo) (p.row a.hi)
    have tri := triangle4 h p.base (p.row a.lo) a.first a.second (p.row a.hi)
    have u := h.proj _ _ (Nat.le_of_lt t.before) a.first (p.row a.lo)
    have v := h.proj _ _ (Nat.le_of_lt t.before) a.second (p.row a.hi)
    have w := h.proj p.base (a.birth-1) (by have := t.before; omega) a.first a.second
    have s := h.sym p.base a.first (p.row a.lo)
    have z := h.sym p.base a.second (p.row a.hi)
    simp only [grid]
    grind

theorem fits (h : Geometry p) (t : RoundTrip p b err a)
    (hd : 0 ≤ d) (size : 40*d ≤ b) (small : 100000000*err ≤ b) :
    Packing.InCell (stairs (grid p) p.last) b d
      (S (grid p) 0) (fine (grid p)) (arc p a) := by
  have hg := validGrid h
  have low := (block hg (Nat.zero_le a.lo)).1
  have top := (block hg t.endOK).1
  have lower := t.gap
  have upper := t.high
  have gain := t.gain
  obtain ⟨left,right⟩ := tripBounds h t
  unfold Packing.InCell
  simp only [arc, fine, show (grid p).n = p.last from rfl]
  rw [stairsAt hg t.endOK, stairsAt hg (Nat.le_trans t.order t.endOK)]
  unfold E
  grind
#print axioms fits


/-- Separation is measured at the earlier birth, in the projected metric,
not in the (possibly noninjective) cumulative coordinate. -/
theorem marksFar (h : Geometry p) {s t u i j : Nat} {x y : X}
    (small : 2*err ≤ d) (st : s ≤ t) (su : s ≤ u)
    (hx : p.D t x (p.row i) ≤ err) (hy : p.D u y (p.row j) ≤ err)
    (sep : 2*d ≤ p.D s x y) (ij : i ≤ j)
    (deep : ∀ k, i ≤ k → k < j → s ≤ p.depth k) :
    S (grid p) i + d ≤ S (grid p) j := by
  have tri := triangle4 h s x (p.row i) (p.row j) y
  have left := h.proj s t st x (p.row i)
  have right := h.proj s u su y (p.row j)
  have road := path h ij deep
  grind

def LOrder (p : View X R) (d : R) (a c : Visit X) :=
  a.lo ≤ c.lo ∧ 2*d ≤ p.D (min a.birth c.birth) a.first c.first
def ROrder (p : View X R) (d : R) (a c : Visit X) :=
  c.hi ≤ a.hi ∧ 2*d ≤ p.D (min c.birth a.birth) c.second a.second

theorem leftSorted (h : Geometry p) (small : 2*err ≤ d) (l : List (Visit X))
    (ok : ∀ a ∈ l, RoundTrip p b err a) (ord : l.Pairwise (LOrder p d)) :
    Packing.Sorted d (l.map (arc p)) := by
  unfold Packing.Sorted
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ ord
  intro a c ha hc ac
  have ta := ok a ha
  have tc := ok c hc
  refine ⟨(block (validGrid h) ac.1).1, ?_⟩
  intro ov
  have q : c.lo < a.hi := liftLt (validGrid h) ov
  apply marksFar h small (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    ta.start tc.start ac.2 ac.1
  intro k le lt
  exact Nat.le_trans (Nat.min_le_left _ _) (ta.deep k le (by omega))

theorem rightSorted (h : Geometry p) (small : 2*err ≤ d) (r : List (Visit X))
    (ok : ∀ a ∈ r, RoundTrip p b err a) (ord : r.Pairwise (ROrder p d)) :
    Packing.Sorted d ((r.map (arc p)).map Packing.rev) := by
  unfold Packing.Sorted
  rw [List.pairwise_map, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ ord
  intro a c ha hc ac
  have ta := ok a ha
  have tc := ok c hc
  have prior := (block (validGrid h) ac.1).1
  simp only [Packing.rev, arc]
  refine ⟨by grind, ?_⟩
  intro ov
  have q : a.lo < c.hi := liftLt (validGrid h) (by grind)
  have fee := marksFar h small (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    tc.finish ta.finish ac.2 ac.1 (by
      intro k le lt
      exact Nat.le_trans (Nat.min_le_right _ _) (ta.deep k (by omega) lt))
  grind

structure Batch (X R : Type) where
  view : View X R
  b : R
  d : R
  err : R
  left : List (Visit X)
  right : List (Visit X)

structure Ready (theta : R) (w : Batch X R) : Prop where
  geom : Geometry w.view
  positive : 0 ≤ w.d
  size : 40*w.d ≤ w.b
  mesh : theta*w.b = 40*w.d
  small : 100000000*w.err ≤ w.b
  tiny : 2*w.err ≤ w.d
  left : w.left.Pairwise (LOrder w.view w.d)
  right : w.right.Pairwise (ROrder w.view w.d)
  trips : ∀ a ∈ w.left ++ w.right, RoundTrip w.view w.b w.err a

def weight (w : Batch X R) :=
  Packing.mass w.b (w.left.map (arc w.view)) +
  Packing.mass w.b (w.right.map (arc w.view))

variable {theta : R}

/-- Alternative to greedy selection: the two oriented sweeps of Packing.
No input budget on the length axis, no assumption about positive debits. -/
theorem cell {w : Batch X R} (r : Ready theta w) :
    theta * weight w ≤ 2147483648 * (fine (grid w.view) - coarse (grid w.view)) := by
  have h := validGrid r.geom
  have le := (block h (Nat.zero_le w.view.last)).1
  have left := leftSorted r.geom r.tiny w.left
    (fun a ha => r.trips a (List.mem_append_left _ ha)) r.left
  have right := rightSorted r.geom r.tiny w.right
    (fun a ha => r.trips a (List.mem_append_right _ ha)) r.right
  have size := r.size
  have pos := r.positive
  have bill := Packing.captured pos (by grind) r.mesh
    (stairsMono h w.view.last) le _ _ left right (by
      intro z hz
      rw [← List.map_append] at hz
      obtain ⟨a, mem, rfl⟩ := List.mem_map.mp hz
      exact fits r.geom (r.trips a mem) pos size r.small)
  rw [stairsAt h (Nat.le_refl _), stairsAt h (Nat.zero_le _)] at bill
  unfold E at bill
  have z : S (grid w.view) 0 = 0 := rfl
  change theta * weight w ≤ 2147483648 * (S (grid w.view) w.view.last -
    ((grid w.view).F w.view.last - (grid w.view).F 0))
  unfold weight
  grind

#print axioms cell

/- The next scale is the next level of one residue class. Restrict to
a common finite window of whole coarsest cells. Fine cells of the earlier
level are exactly the next coarse list, including the outside zero cells. -/
def coarseCost (w : Batch X R) := coarse (grid w.view)
def fineCost (w : Batch X R) := fine (grid w.view)
def coarseList (w : Batch X R) : R :=
  w.view.D w.view.base (w.view.row 0) (w.view.row w.view.last)
def pieces (w : Batch X R) :=
  (List.range w.view.last).map (grid w.view).len

theorem sumMap {B : Type} (xs : List A) (f : A → B) (g : B → R) :
    tot (xs.map f) g = tot xs (fun a => g (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons, cons, cons, ih]

theorem sumAppend (xs ys : List A) (f : A → R) :
    tot (xs ++ ys) f = tot xs f + tot ys f := by
  induction xs with
  | nil => rw [List.nil_append, nil]; grind
  | cons a xs ih => rw [List.cons_append, cons, cons, ih]; grind

theorem sumPieces (ws : List (Batch X R)) :
    tot (ws.flatMap pieces) id = tot ws fineCost := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    rw [List.flatMap_cons, sumAppend, ih, cons]
    unfold pieces
    rw [sumMap]
    exact congrArg (fun z => z + tot ws fineCost) (fineTotal (grid a.view))

theorem sumCoarse (ws : List (Batch X R))
    (h : ∀ w ∈ ws, Geometry w.view) :
    tot (ws.map coarseList) id = tot ws coarseCost := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    rw [List.map_cons, cons, cons, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    exact congrArg (fun z => z + tot ws coarseCost) (coarseEq (h a List.mem_cons_self)).symm

theorem align (xs ys : List (Batch X R))
    (next : ∀ w ∈ ys, Geometry w.view)
    (matchGrid : xs.flatMap pieces = ys.map coarseList) :
    tot xs fineCost = tot ys coarseCost := by
  rw [← sumPieces, matchGrid, sumCoarse ys next]

theorem subTotal (xs : List A) (f g : A → R) :
    tot xs (fun a => f a - g a) = tot xs f - tot xs g := by
  induction xs with
  | nil => rw [nil, nil, nil]; grind
  | cons a xs ih => rw [cons, cons, cons, ih]; grind

theorem singleScale (ws : List (Batch X R)) (h : ∀ w ∈ ws, theta * weight w ≤ 2147483648 * (fineCost w - coarseCost w)) :
    theta * tot ws weight ≤ 2147483648 * (tot ws fineCost - tot ws coarseCost) := by
  have m := Cross.mono ws (f := fun w => theta * weight w)
    (g := fun w => 2147483648 * (fineCost w - coarseCost w))
    (fun w hw => h w hw)
  rw [Cross.times, Cross.times, subTotal] at m
  exact m

theorem sumPositive (xs : List A) (f : A → R) (pos : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ tot xs f := by
  have m := Cross.mono xs (f := fun _ => 0) pos
  rw [Cross.zero xs (fun _ _ => rfl)] at m
  exact m

theorem metricPositive (h : Geometry p) (s : Nat) (x y : X) : 0 ≤ p.D s x y := by
  have t := h.tri s x y x
  have r := h.refl s x
  have q := h.sym s x y
  grind

def Level (X R : Type) := Nat → List (Batch X R)

def levelCost (L : Level X R) (i : Nat) := tot (L i) coarseCost

def capturedCost (L : Level X R) (m : Nat) :=
  tot (List.range m) (fun i => tot (L i) weight)

theorem levelStep {L : Level X R} {i : Nat}
    (h : ∀ w ∈ L i, theta * weight w ≤ 2147483648 * (fineCost w - coarseCost w))
    (next : ∀ w ∈ L (i+1), Geometry w.view)
    (matchGrid : (L i).flatMap pieces = (L (i+1)).map coarseList) :
    theta * tot (L i) weight ≤ 2147483648*(levelCost L (i+1) - levelCost L i) := by
  have m := singleScale (L i) h
  rw [align _ _ next matchGrid] at m
  exact m

/-- One common-shift residue class. No hypothesis on the total excess.
The endpoint level m has no charge, only the final coarse distances. -/
theorem residueVia {L : Level X R} {m : Nat} {length : R}
    (h : ∀ i, i < m → ∀ w ∈ L i, theta * weight w ≤ 2147483648 * (fineCost w - coarseCost w))
    (geom : ∀ i, i ≤ m → ∀ w ∈ L i, Geometry w.view)
    (join : ∀ i, i < m → (L i).flatMap pieces = (L (i+1)).map coarseList)
    (inside : Batch X R → R)
    (motion : ∀ w ∈ L m, coarseList w ≤ 3 * inside w)
    (partition : tot (L m) inside ≤ length) :
    theta * capturedCost L m ≤ 3*2147483648 * length := by
  have back := Cross.mono (List.range m)
    (f := fun i => theta * tot (L i) weight)
    (g := fun i => 2147483648 * (levelCost L (i+1) - levelCost L i))
    (fun i hi => levelStep (h i (List.mem_range.mp hi))
      (geom (i+1) (List.mem_range.mp hi)) (join i (List.mem_range.mp hi)))
  rw [Cross.times, Cross.times, telescope] at back
  have first : 0 ≤ levelCost L 0 := by
    apply sumPositive
    intro w hw
    have r := geom 0 (Nat.zero_le _) w hw
    unfold coarseCost
    rw [coarseEq r]
    exact metricPositive r _ _ _
  have last : levelCost L m ≤ 3*length := by
    have v := Cross.mono (L m) (f := coarseCost)
      (g := fun w => 3 * inside w) (by
        intro w hw
        unfold coarseCost
        rw [coarseEq (geom m (Nat.le_refl m) w hw)]
        exact motion w hw)
    rw [Cross.times] at v
    unfold levelCost
    grind
  unfold capturedCost
  grind

theorem residue {L : Level X R} {m : Nat} {length : R}
    (h : ∀ i, i < m → ∀ w ∈ L i, Ready theta w)
    (geom : ∀ i, i ≤ m → ∀ w ∈ L i, Geometry w.view)
    (join : ∀ i, i < m → (L i).flatMap pieces = (L (i+1)).map coarseList)
    (inside : Batch X R → R)
    (motion : ∀ w ∈ L m, coarseList w ≤ 3 * inside w)
    (partition : tot (L m) inside ≤ length) :
    theta * capturedCost L m ≤ 3*2147483648 * length := by
  exact residueVia (fun i hi w hw => cell (h i hi w hw)) geom join inside motion partition
#print axioms residue


/- Direct greedy proof, independent of Packing.sweep. A cluster contains
its center and rejected intervals assigned to it. Membership and relative
length are the only geometric inputs for the span estimate. -/
theorem marksInSpan {hi : R} (xs : List (Packing.Arc R)) (ord : Packing.Sorted d xs)
    (long : ∀ z ∈ xs, z.x + d ≤ z.y) (bound : ∀ z ∈ xs, z.x ≤ hi) :
    ∀ lo : R, lo ≤ hi+d → (∀ z ∈ xs, lo ≤ z.x) →
      Packing.mass d xs ≤ hi-lo+d := by
  induction xs with
  | nil => intro lo ok _; rw [Packing.mass]; grind
  | cons z zs ih =>
    intro lo ok bot
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    have l := long z List.mem_cons_self
    have t := bot z List.mem_cons_self
    have u := bound z List.mem_cons_self
    have a := ih rest (fun v hv => long v (List.mem_cons_of_mem _ hv))
      (fun v hv => bound v (List.mem_cons_of_mem _ hv)) (z.x+d) (by grind)
      (by
        intro c hc
        have sep := first c hc
        by_cases ov : c.x < z.y
        · exact sep.2 ov
        · grind)
    rw [Packing.mass]
    grind

def Cluster (a z : Packing.Arc R) :=
  z.x ≤ a.y ∧ a.x ≤ z.y ∧ z.y - z.x ≤ a.y - a.x

theorem groupSide {a : Packing.Arc R} (hd : 0 ≤ d) (pa : a.x ≤ a.y)
    (xs : List (Packing.Arc R)) (ord : Packing.Sorted d xs)
    (near : ∀ z ∈ xs, Cluster a z) (long : ∀ z ∈ xs, z.x + d ≤ z.y) :
    Packing.mass d xs ≤ 3*(a.y-a.x)+d := by
  have bounds : ∀ z ∈ xs, 2*a.x-a.y ≤ z.x ∧ z.x ≤ 2*a.y-a.x := by
    intro z hz
    have l := long z hz
    obtain ⟨u,v,w⟩ := near z hz
    grind
  have m := marksInSpan xs ord long (fun z hz => (bounds z hz).2)
    (2*a.x-a.y) (by grind) (fun z hz => (bounds z hz).1)
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem meshMass (xs : List (Packing.Arc R)) (mesh : theta*b = 40*d) :
    theta*Packing.mass b xs = 40*Packing.mass d xs := by
  rw [Packing.linear theta, Packing.linear 40, mesh]

theorem groupBill {a : Packing.Arc R} {lo hi : R} {f : R → R}
    (hd : 0 ≤ d) (size : 40*d ≤ b) (mesh : theta*b = 40*d)
    (center : Packing.InCell f b d lo hi a)
    (l r : List (Packing.Arc R))
    (ol : Packing.Sorted d l) (or' : Packing.Sorted d (r.map Packing.rev))
    (near : ∀ z ∈ l ++ r, Cluster a z)
    (long : ∀ z ∈ l ++ r, z.x+d ≤ z.y) :
    theta * (Packing.mass b l + Packing.mass b r) ≤ 2147483648 * (f a.y - f a.x) := by
  obtain ⟨_,_,wide,pos,price⟩ := center
  have left := groupSide hd (a := a) (by grind) l ol
    (fun z hz => near z (List.mem_append_left _ hz))
    (fun z hz => long z (List.mem_append_left _ hz))
  have right := groupSide hd (a := Packing.rev a) (by simp only [Packing.rev]; grind)
    _ or' (by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      obtain ⟨q,w,e⟩ := near v (List.mem_append_right _ hv)
      simp only [Cluster,Packing.rev]
      grind) (by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      have := long v (List.mem_append_right _ hv)
      simp only [Packing.rev]; grind)
  rw [Packing.revMass] at right
  simp only [Packing.rev] at right
  have lcost := meshMass l mesh
  have rcost := meshMass r mesh
  have eq : theta*(Packing.mass b l + Packing.mass b r) =
      theta*Packing.mass b l + theta*Packing.mass b r := by grind
  grind

def amt (p : View X R) (b : R) (xs : List (Visit X)) :=
  Packing.mass b (xs.map (arc p))

theorem amtTotal (p : View X R) (b : R) (xs : List (Visit X)) :
    amt p b xs = tot xs (fun _ => b) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold amt at *
    rw [List.map_cons,Packing.mass,cons,ih]

theorem permTotal (xs ys : List A) (f : A → R) (perm : xs.Perm ys) :
    tot xs f = tot ys f := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [cons,cons,ih]
  | swap x y l => rw [cons,cons,cons,cons]; grind
  | trans _ _ e g => exact e.trans g

theorem splitMass (p : View X R) (b : R) (xs ys : List (Visit X))
    (f : Visit X → List (Visit X)) (perm : (xs.flatMap f).Perm ys) :
    amt p b ys = tot xs (fun a => amt p b (f a)) := by
  rw [amtTotal, ← permTotal _ _ _ perm]
  clear perm
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, sumAppend, cons, amtTotal, ih]

structure Selection (w : Batch X R) where
  chosen : List (Visit X)
  l : Visit X → List (Visit X)
  r : Visit X → List (Visit X)
  unique : chosen.Nodup
  subset : ∀ a ∈ chosen, a ∈ w.left ++ w.right
  disjoint : ∀ a ∈ chosen, ∀ c ∈ chosen, a ≠ c →
    (arc w.view a).y ≤ (arc w.view c).x ∨ (arc w.view c).y ≤ (arc w.view a).x
  left : ∀ a ∈ chosen, (l a).Sublist w.left
  right : ∀ a ∈ chosen, (r a).Sublist w.right
  partitionL : (chosen.flatMap l).Perm w.left
  partitionR : (chosen.flatMap r).Perm w.right
  touches : ∀ a ∈ chosen, ∀ z ∈ l a ++ r a,
    Cluster (arc w.view a) (arc w.view z)
#print axioms groupBill

theorem chosenBill {w : Batch X R} (h : Ready theta w) (s : Selection w)
    (a : Visit X) (ha : a ∈ s.chosen) :
    theta * (amt w.view w.b (s.l a) + amt w.view w.b (s.r a)) ≤
    2147483648 * (E (grid w.view) a.hi - E (grid w.view) a.lo) := by
  have hl := s.left a ha
  have hr := s.right a ha
  have l := leftSorted h.geom h.tiny (s.l a)
    (fun z hz => h.trips z (List.mem_append_left _ (hl.subset hz))) (h.left.sublist hl)
  have r := rightSorted h.geom h.tiny (s.r a)
    (fun z hz => h.trips z (List.mem_append_right _ (hr.subset hz))) (h.right.sublist hr)
  have ta := h.trips a (s.subset a ha)
  have bill := groupBill h.positive h.size h.mesh
    (fits h.geom ta h.positive h.size h.small) _ _ l r (by
      intro z hz
      rw [← List.map_append] at hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact s.touches a ha v hv) (by
      intro z hz
      rw [← List.map_append] at hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      have whole : v ∈ w.left ++ w.right := by
        rcases List.mem_append.mp hv with vl | vr
        · exact List.mem_append_left _ (hl.subset vl)
        · exact List.mem_append_right _ (hr.subset vr)
      exact (fits h.geom (h.trips v whole) h.positive h.size h.small).2.2.1)
  have g := validGrid h.geom
  change _ ≤ 2147483648 * (stairs (grid w.view) w.view.last (S (grid w.view) a.hi)
    - stairs (grid w.view) w.view.last (S (grid w.view) a.lo)) at bill
  rw [stairsAt g ta.endOK, stairsAt g (Nat.le_trans ta.order ta.endOK)] at bill
  exact bill

theorem greedyCell {w : Batch X R} (h : Ready theta w) (s : Selection w) :
    theta * weight w ≤ 2147483648 * (fineCost w - coarseCost w) := by
  have bills := Cross.mono s.chosen (chosenBill h s)
  rw [Cross.times, Cross.plus, Cross.times] at bills
  rw [← splitMass w.view w.b _ _ _ s.partitionL,
      ← splitMass w.view w.b _ _ _ s.partitionR] at bills
  have paid := selected (validGrid h.geom) s.chosen Visit.lo Visit.hi s.unique
    (fun a ha => by
      have ta := h.trips a (s.subset a ha)
      exact ⟨ta.order,ta.endOK⟩) s.disjoint
  change theta * (amt w.view w.b w.left + amt w.view w.b w.right) ≤
    2147483648 * (fine (grid w.view) - coarse (grid w.view))
  grind
#print axioms greedyCell

theorem greedyResidue {L : Level X R} {m : Nat} {length : R}
    (h : ∀ i, i < m → ∀ w ∈ L i, Ready theta w)
    (chosen : ∀ i, i < m → ∀ w ∈ L i, Selection w)
    (geom : ∀ i, i ≤ m → ∀ w ∈ L i, Geometry w.view)
    (join : ∀ i, i < m → (L i).flatMap pieces = (L (i+1)).map coarseList)
    (inside : Batch X R → R)
    (motion : ∀ w ∈ L m, coarseList w ≤ 3 * inside w)
    (partition : tot (L m) inside ≤ length) :
    theta * capturedCost L m ≤ 3*2147483648 * length := by
  exact residueVia (fun i hi w hw => greedyCell (h i hi w hw) (chosen i hi w hw))
    geom join inside motion partition
#print axioms greedyResidue


/- Bridge from the original positions to the rounded geometry. N is
the price norm distance at a given projection, D the metric rho.
The curve is only observed through projections on the visit window. -/
structure Sampling (X R : Type) where
  N : Nat → X → X → R
  tick : Nat → R
  curve : R → X

structure Sampled (p : View X R) (s : Sampling X R) : Prop where
  sym : ∀ t x y, s.N t x y = s.N t y x
  tri : ∀ t x y z, s.N t x z ≤ s.N t x y + s.N t y z
  lower : ∀ t x y, s.N t x y ≤ 5*p.D t x y
  upper : ∀ t x y, p.D t x y ≤ 3*s.N t x y
  time : ∀ i j, i ≤ j → s.tick i ≤ s.tick j
  samples : ∀ i, i ≤ p.last → p.row i = s.curve (s.tick i)

structure Window (p : View X R) (s : Sampling X R) (b e : R) (a : Visit X)
    (u v : R) : Prop where
  positive : 0 < b
  resolution : 100*e ≤ b
  earlier : p.base < a.birth
  first : s.N a.birth a.first (s.curve u) ≤ e
  second : s.N a.birth a.second (s.curve v) ≤ e
  ordered : u ≤ v
  lipschitz : ∀ x y, u ≤ x → x ≤ y → y ≤ v →
    s.N a.birth (s.curve x) (s.curve y) ≤ y-x
  minDepth : ∀ i, u ≤ s.tick i → s.tick (i+1) ≤ v → a.birth ≤ p.depth i
  inwardL : u ≤ s.tick a.lo ∧ s.tick a.lo ≤ u+e
  inwardR : v-e ≤ s.tick a.hi ∧ s.tick a.hi ≤ v
  endOK : a.hi ≤ p.last
  gap : 2*b < 5*s.N a.birth a.first a.second
  diameter : s.N a.birth a.first a.second ≤ 64*b
  gain : b ≤ 26624*(p.D a.birth a.first a.second -
                     p.D (a.birth-1) a.first a.second)

variable {s : Sampling X R} {e u v : R}

theorem strictRound (c : Sampled p s) (z : Window p s b e a u v) :
    s.tick a.lo < s.tick a.hi ∧ a.lo < a.hi := by
  have l := z.first
  have r := z.second
  have m := z.lipschitz u v (by grind) z.ordered (by grind)
  have f := c.tri a.birth a.first (s.curve u) a.second
  have j := c.tri a.birth (s.curve u) (s.curve v) a.second
  have k := c.sym a.birth a.second (s.curve v)
  have g := z.gap
  have d := z.resolution
  have pb := z.positive
  have il := z.inwardL
  have ir := z.inwardR
  have lt : s.tick a.lo < s.tick a.hi := by grind
  refine ⟨lt, ?_⟩
  by_cases le : a.hi ≤ a.lo
  · have := c.time _ _ le; grind
  · omega

theorem rounded (c : Sampled p s) (z : Window p s b e a u v) :
    RoundTrip p b (6*e) a := by
  obtain ⟨lt,ij⟩ := strictRound c z
  have la := z.inwardL
  have ra := z.inwardR
  refine ⟨Nat.le_of_lt ij, z.endOK, z.earlier, ?_, ?_, ?_, ?_, ?_, z.gain⟩
  · intro i l r
    have x := c.time _ _ l
    have y := c.time (i+1) a.hi r
    apply z.minDepth i <;> grind
  · rw [c.samples _ (Nat.le_trans (Nat.le_of_lt ij) z.endOK)]
    have f := z.first
    have t := c.tri a.birth a.first (s.curve u) (s.curve (s.tick a.lo))
    have r := c.upper a.birth a.first (s.curve (s.tick a.lo))
    have m := z.lipschitz u (s.tick a.lo) (by grind) la.1 (by grind)
    grind
  · rw [c.samples _ z.endOK]
    have f := z.second
    have t := c.tri a.birth a.second (s.curve v) (s.curve (s.tick a.hi))
    have y := c.sym a.birth (s.curve v) (s.curve (s.tick a.hi))
    have r := c.upper a.birth a.second (s.curve (s.tick a.hi))
    have m := z.lipschitz (s.tick a.hi) v (by grind) ra.2 (by grind)
    grind
  · have := c.lower a.birth a.first a.second
    have g := z.gap
    grind
  · have := c.upper a.birth a.first a.second
    have g := z.diameter
    grind

/-- e is eta*b, with 4096 eta = theta. The level scale and the
packing spacing d are supplied in the ring without dividing by 40. -/
structure Raw (theta : R) (w : Batch X R) (s : Sampling X R) (e : R) : Prop where
  geom : Geometry w.view
  sampled : Sampled w.view s
  positive : 0 ≤ e
  unit : 2^84*e = w.b
  ratio : theta*w.b = 4096*e
  spacing : theta*w.b = 40*w.d
  error : w.err = 6*e
  left : w.left.Pairwise (fun a c => a.lo ≤ c.lo ∧
    theta*w.b < s.N (min a.birth c.birth) a.first c.first)
  right : w.right.Pairwise (fun a c => c.hi ≤ a.hi ∧
    theta*w.b < s.N (min c.birth a.birth) c.second a.second)
  windows : ∀ a ∈ w.left ++ w.right, ∃ u v, Window w.view s w.b e a u v

theorem ready {w : Batch X R} (r : Raw theta w s e) : Ready theta w := by
  have hr := r.ratio
  have hu := r.unit
  have hm := r.spacing
  have hp := r.positive
  have he := r.error
  refine ⟨r.geom, by grind, by grind, hm, by grind, by grind, ?_, ?_, ?_⟩
  · apply List.Pairwise.imp _ r.left
    intro a c ac
    have := r.sampled.lower (min a.birth c.birth) a.first c.first
    exact ⟨ac.1, by grind⟩
  · apply List.Pairwise.imp _ r.right
    intro a c ac
    have := r.sampled.lower (min c.birth a.birth) c.second a.second
    exact ⟨ac.1, by grind⟩
  · intro a ha
    obtain ⟨x,y,z⟩ := r.windows a ha
    rw [he]
    exact rounded r.sampled z

theorem rawCell {w : Batch X R} (r : Raw theta w s e) :
    theta * weight w ≤ 2147483648 * (fineCost w - coarseCost w) :=
  cell (ready r)
#print axioms strictRound
#print axioms rawCell

/- Finite random translation. A common uniform list of offsets has
a measure-preserving quarter-period shift for each individual scale.
Phases are distances from the first witness to the next boundary in
[0,4q). Boundary hits at the right end use the closed-cell convention.
No independence across visits is used. -/
variable {Ω : Type}

structure Phase (Ω R : Type) where
  q : R
  span : R
  offset : Ω → R
  rotate : Ω → Ω

structure Uniform (xs : List Ω) (f : Phase Ω R) : Prop where
  positive : 0 < f.q
  short : f.span ≤ f.q
  modPeriod : ∀ x, 0 ≤ f.offset x ∧ f.offset x < 4*f.q
  rotation : ∀ x, f.offset (f.rotate x) = f.offset x + f.q ∨
    f.offset (f.rotate x) = f.offset x - 3*f.q
  perm : (xs.map f.rotate).Perm xs

open Classical in
noncomputable def hit (f : Phase Ω R) (b : R) (x : Ω) :=
  if f.offset x < f.span then 0 else b

theorem fourShifts {xs : List Ω} {f : Phase Ω R} (h : Uniform xs f)
    (pos : 0 ≤ b) (x : Ω) :
    3*b ≤ hit f b x + hit f b (f.rotate x) +
    hit f b (f.rotate (f.rotate x)) + hit f b (f.rotate (f.rotate (f.rotate x))) := by
  have a := h.rotation x
  have c := h.rotation (f.rotate x)
  have d := h.rotation (f.rotate (f.rotate x))
  have p := h.modPeriod x
  have r := h.modPeriod (f.rotate x)
  have s := h.modPeriod (f.rotate (f.rotate x))
  have t := h.modPeriod (f.rotate (f.rotate (f.rotate x)))
  have l := h.short
  have g := h.positive
  unfold hit
  grind

theorem captureLower {xs : List Ω} {f : Phase Ω R} (h : Uniform xs f)
    (pos : 0 ≤ b) :
    tot xs (fun _ => 3*b) ≤ 4*tot xs (hit f b) := by
  have eq (g : Ω → R) : tot xs (fun x => g (f.rotate x)) = tot xs g := by
    rw [← sumMap xs f.rotate g]
    exact permTotal _ _ _ h.perm
  have m := Cross.mono xs (f := fun _ => 3*b)
    (g := fun x => hit f b x + hit f b (f.rotate x) +
       hit f b (f.rotate (f.rotate x)) + hit f b (f.rotate (f.rotate (f.rotate x))))
    (fun x _ => fourShifts h pos x)
  rw [Cross.plus, Cross.plus, Cross.plus, eq (fun x => hit f b (f.rotate (f.rotate x))),
    eq (fun x => hit f b (f.rotate x)), eq (hit f b)] at m
  grind

theorem constCompare (xs : List A) (ne : xs ≠ []) {x y : R}
    (p : tot xs (fun _ => x) ≤ tot xs (fun _ => y)) : x ≤ y := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons a xs ih =>
    rw [cons, cons] at p
    by_cases h : xs = []
    · subst xs; rw [nil,nil] at p; grind
    · by_cases z : x ≤ y
      · exact z
      · exact ih h (by grind)

theorem finiteCapture (xs : List Ω) (ne : xs ≠ []) (marks : List A)
    (mass : A → R) (ph : A → Phase Ω R) (pos : ∀ a ∈ marks, 0 ≤ mass a)
    (rot : ∀ a ∈ marks, Uniform xs (ph a)) (cap : R)
    (upper : ∀ x ∈ xs, tot marks (fun a => hit (ph a) (mass a) x) ≤ cap) :
    3*tot marks mass ≤ 4*cap := by
  have m := Cross.mono marks (fun a ha => captureLower (rot a ha) (pos a ha))
  rw [Cross.swap, Cross.times marks 4, Cross.swap marks xs (fun a => hit (ph a) (mass a))] at m
  have up := Cross.mono xs upper
  have a := OrderedRing.mul_le_mul_of_nonneg_left up (show (0:R) ≤ 4 by grind)
  apply constCompare xs ne
  have id : (fun _ : Ω => 3*tot marks mass) =
      (fun _ : Ω => tot marks (fun i => 3 * mass i)) := by
    funext x; rw [Cross.times]
  rw [id, Cross.times xs 4 (fun _ => cap)]
  grind
#print axioms finiteCapture



/-- A level chain for one shift and one residue class. The last level
only supplies the endpoints and the physical lengths inside the row. -/
structure Chain (X R : Type) where
  L : Level X R
  m : Nat
  inside : Batch X R → R
  samp : Nat → Batch X R → Sampling X R
  unit : Nat → Batch X R → R

def takeCost (c : Chain X R) := capturedCost c.L c.m

structure Realized (theta length : R) (c : Chain X R) : Prop where
  raw : ∀ i, i < c.m → ∀ w ∈ c.L i, Raw theta w (c.samp i w) (c.unit i w)
  join : ∀ i, i < c.m → (c.L i).flatMap pieces = (c.L (i+1)).map coarseList
  last : ∀ w ∈ c.L c.m, Geometry w.view
  samples : ∀ w ∈ c.L c.m, Sampled w.view (c.samp c.m w)
  move : ∀ w ∈ c.L c.m, (c.samp c.m w).N w.view.base
    (w.view.row 0) (w.view.row w.view.last) ≤ c.inside w
  partition : tot (c.L c.m) c.inside ≤ length

theorem chainBound {length : R} {c : Chain X R} (r : Realized theta length c) :
    theta * takeCost c ≤ 3*2147483648 * length := by
  apply residue (L := c.L) (m := c.m)
    (fun i hi w hw => ready (r.raw i hi w hw)) _ r.join c.inside _ r.partition
  · intro i hi w hw
    by_cases eq : i = c.m
    · subst i; exact r.last w hw
    · exact (r.raw i (by omega) w hw).geom
  · intro w hw
    have m := r.move w hw
    have u := (r.samples w hw).upper w.view.base (w.view.row 0) (w.view.row w.view.last)
    unfold coarseList
    grind

theorem combineClasses {I : Type} {g length : R} (cs : List I)
    (count : tot cs (fun _ => (1:R)) = 512*g)
    (inv : (2:R)^72*theta = 1)
    (run : I → Chain X R) (ok : ∀ i ∈ cs, Realized theta length (run i)) :
    tot cs (fun i => takeCost (run i)) ≤ 3*2^112*g*length := by
  have m := Cross.mono cs (fun i hi => chainBound (ok i hi))
  rw [Cross.times cs theta] at m
  have sum : tot cs (fun _ => 3*2147483648 * length) =
      3*2147483648*length * (512*g) := by
    rw [← count, ← Cross.times]
    have eq : (fun _ : I => 3*2147483648*length * 1) =
        (fun _ => 3*2147483648*length) := by funext; grind
    rw [eq]
  rw [sum] at m
  have up := OrderedRing.mul_le_mul_of_nonneg_left m (show (0:R) ≤ 2^72 by grind)
  have elim (a : R) : 2^72*(theta*a) = a := by
    rw [show 2^72*(theta*a) = (2^72*theta)*a by grind, inv]; grind
  rw [elim] at up
  have eq : (2:R)^72 * (3*2147483648*length*(512*g)) = 3*2^112*g*length := by grind
  rw [eq] at up
  exact up

/-- The accounting identity says precisely which captured visits the
coarse cells list for each phase. It has no inequality or excess term. -/
theorem rowBound {I : Type} {g length : R} (xs : List Ω) (ne : xs ≠ [])
    (marks : List A) (mass : A → R) (ph : A → Phase Ω R)
    (pos : ∀ a ∈ marks, 0 ≤ mass a) (rot : ∀ a ∈ marks, Uniform xs (ph a))
    (cs : List I) (count : tot cs (fun _ => (1:R)) = 512*g)
    (inv : (2:R)^72*theta = 1)
    (run : Ω → I → Chain X R)
    (ok : ∀ x ∈ xs, ∀ i ∈ cs, Realized theta length (run x i))
    (enumerate : ∀ x ∈ xs, tot marks (fun a => hit (ph a) (mass a) x) =
      tot cs (fun i => takeCost (run x i))) :
    tot marks mass ≤ 2^114*g*length := by
  have m := finiteCapture xs ne marks mass ph pos rot (3*2^112*g*length) (by
    intro x hx
    rw [enumerate x hx]
    exact combineClasses cs count inv (run x) (ok x hx))
  grind
#print axioms chainBound
#print axioms rowBound

/- Finite row certificates. With the slack in the published numerical
target one need not use a limit: the added length may be as large as
three times the original length. This also works in a nondense ring
whenever the stated row and shift certificates can be supplied. -/
structure Row (A Ω I X R : Type) where
  xs : List Ω
  marks : List A
  mass : A → R
  ph : A → Phase Ω R
  classes : List I
  length : R
  run : Ω → I → Chain X R

variable {I : Type}
def bill (r : Row A Ω I X R) := tot r.marks r.mass

structure Certified (theta g : R) (r : Row A Ω I X R) : Prop where
  nonempty : r.xs ≠ []
  pos : ∀ a ∈ r.marks, 0 ≤ r.mass a
  rot : ∀ a ∈ r.marks, Uniform r.xs (r.ph a)
  count : tot r.classes (fun _ => (1:R)) = 512*g
  ok : ∀ x ∈ r.xs, ∀ i ∈ r.classes, Realized theta r.length (r.run x i)
  enumerate : ∀ x ∈ r.xs, tot r.marks (fun a => hit (r.ph a) (r.mass a) x) =
    tot r.classes (fun i => takeCost (r.run x i))

theorem rows {g : R} (rs : List (Row A Ω I X R))
    (inv : (2:R)^72*theta = 1) (cert : ∀ r ∈ rs, Certified theta g r) :
    tot rs bill ≤ 2^114*g*tot rs Row.length := by
  rw [← Cross.times]
  apply Cross.mono
  intro r hr
  have c := cert r hr
  exact rowBound r.xs c.nonempty r.marks r.mass r.ph c.pos c.rot
    r.classes c.count inv r.run c.ok c.enumerate

theorem doubleBound {g original : R} (rs : List (Row A Ω I X R))
    (inv : (2:R)^72*theta = 1) (pos : 0 ≤ g)
    (cert : ∀ r ∈ rs, Certified theta g r)
    (perturbation : tot rs Row.length ≤ 4 * original) :
    tot rs bill ≤ 2^116*g*original := by
  have raw := rows rs inv cert
  have k := OrderedRing.mul_nonneg (show (0:R) ≤ 2^114 by grind) pos
  have raised := OrderedRing.mul_le_mul_of_nonneg_left perturbation k
  have eq : (2:R)^114*g*(4*original) = 2^116*g*original := by grind
  rw [eq] at raised
  grind

#print axioms flat
#print axioms overlap
#print axioms live
#print axioms increase
#print axioms doubleBound

/-- Build the enumeration equality from a permutation of individual
weights. Add one zero for each miss before comparing the lists. -/
theorem flattenSum {B : Type} (xs : List B) (f : B → List R) :
    tot (xs.flatMap f) id = tot xs (fun x => tot (f x) id) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sumAppend,cons,ih]

def weights (w : Batch X R) := (w.left ++ w.right).map (fun _ => w.b)
def allWeights (c : Chain X R) :=
  (List.range c.m).flatMap (fun i => (c.L i).flatMap weights)

theorem weightsTotal (w : Batch X R) : tot (weights w) id = weight w := by
  unfold weights
  rw [sumMap]
  change tot (w.left ++ w.right) (fun _ => w.b) =
    amt w.view w.b w.left + amt w.view w.b w.right
  rw [sumAppend,amtTotal,amtTotal]

theorem allWeightsTotal (c : Chain X R) : tot (allWeights c) id = takeCost c := by
  unfold allWeights
  rw [flattenSum]
  simp only [flattenSum, weightsTotal]
  rfl

theorem enumeratePerm (r : Row A Ω I X R) (x : Ω) (miss : List R)
    (z : ∀ e ∈ miss, e = 0)
    (perm : (r.marks.map (fun a => hit (r.ph a) (r.mass a) x)).Perm
      ((r.classes.flatMap (fun i => allWeights (r.run x i))) ++ miss)) :
    tot r.marks (fun a => hit (r.ph a) (r.mass a) x) =
      tot r.classes (fun i => takeCost (r.run x i)) := by
  have h := permTotal _ _ id perm
  rw [sumMap, sumAppend, flattenSum, Cross.zero miss (f := id) z] at h
  simp only [allWeightsTotal, id_eq] at h
  grind
#print axioms enumeratePerm
end Double
