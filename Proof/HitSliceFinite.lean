module

public import Mathlib.Data.List.Flatten
public import Proof.HitSlice

@[expose] public section

/-! Spatial atoms are actual unit edges on the refined event clock. The
right endpoint picks the unique half-open cell (lo,hi]. -/
noncomputable section
namespace HitSlice
open Height CutGeom CutGeom.Scene Cross
set_option maxHeartbeats 800000
variable {M E Row I : Type}

def pick (cs : List (Cell ℝ)) (y : ℝ) : Cell ℝ := by
  classical
  exact if h : ∃ c ∈ cs, c.lo < y ∧ y ≤ c.hi then h.choose else ⟨y,y,y⟩

theorem pick_eq {cs : List (Cell ℝ)} {a b y : ℝ} {c : Cell ℝ}
    (h : Chain a b cs) (mc : c ∈ cs) (hy : c.lo < y ∧ y ≤ c.hi) :
    pick cs y = c := by
  have ex : ∃ c ∈ cs, c.lo < y ∧ y ≤ c.hi := ⟨c,mc,hy⟩
  rw [pick,dite_eq_left ex]
  exact uniqueCell h ex.choose_spec.1 mc ex.choose_spec.2 hy

theorem totalAppend {X : Type} (xs ys : List X) (f : X → ℝ) :
    tot (xs ++ ys) f = tot xs f + tot ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,Cross.cons,Cross.cons,ih,add_assoc]

def edges (rows : List Row) (n : ℕ) := rows ×ˢ List.range n
def cost (arc : Row → ℕ → ℝ) (x : Row × ℕ) := arc x.1 (x.2+1) - arc x.1 x.2

theorem edgeSum (rows : List Row) (n : ℕ) (arc : Row → ℕ → ℝ) :
    tot (edges rows n) (cost arc) = tot rows (fun l => arc l n - arc l 0) := by
  induction rows with
  | nil => rfl
  | cons l ls ih =>
    unfold edges at *
    rw [List.product_cons,totalAppend,ih,Cross.cons,totMap]
    congr 1
    clear ih
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,totalAppend,ih,Cross.cons,Cross.nil]
      dsimp only [cost]
      ring

def strip (l : Row) (s k : ℕ) := (List.range' s k).map (fun j => (l,j))

theorem strip_sub {l : Row} {ls : List Row} {s k n : ℕ} (ml : l ∈ ls)
    (endpt : s+k ≤ n) : (strip l s k).Sublist (edges ls n) := by
  have h : (List.range' s k).Sublist (List.range n) := by
    rw [List.range_eq_range',show n = (s + k) + (n-(s+k)) by omega,← List.range'_append_1]
    apply List.Sublist.trans _ (List.sublist_append_left _ _)
    rw [← List.range'_append_1,zero_add]
    exact List.sublist_append_right _ _
  have t : [l].Sublist ls := List.singleton_sublist.mpr ml
  have sub : (edges [l] n).Sublist (edges ls n) :=
    t.flatMap (fun a => (List.range n).map fun j => (a,j))
  apply List.Sublist.trans _ sub
  simpa only [strip,edges,List.product_cons,List.nil_product,List.append_nil] using
    h.map (fun j => (l,j))

variable (g : Scene ℝ M E Row) (m : Motion ℝ M Row) (d : Distances ℝ M E Row)
    (cs : M → List (Cell ℝ)) (N : ℕ)

/-- Only local values of the original path. The cells and the three
points in each bracket are subsequently constructed by continuous sampling. -/
structure Windows : Prop where
  chain : ∀ A ∈ g.marks, Chain (d.r*g.b A/4) (d.r*g.b A) (cs A)
  bands : ∀ A ∈ g.marks, ∀ c ∈ cs A, ∀ e ∈ g.labels,
    Cut c (d.f A e - 200*g.be e) ∧ Cut c (d.f A e + 200*g.be e)
  events : ∀ A ∈ g.marks, ∀ c ∈ cs A, ∀ B ∈ g.marks, ∀ l ∈ g.witnesses B,
    Cut c (m.err A l (m.visit B l)) ∧ Cut c (m.err A l (g.finish B l))
  pass : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, ∀ c ∈ cs A,
    ∃ s p t, Bracket (m.err A l) (m.visit A l) (g.finish A l) c s p t
  step : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, ∀ u, m.visit A l ≤ u → u < g.finish A l →
    m.err A l (u+1) - m.err A l u ≤ m.arc l (u+1) - m.arc l u

variable (Q U : ℝ) (home : E → I) (i : I)
def Smaller (A : M) (l : Row) (c : Cell ℝ) : Prop :=
  ∃ (B : g.MarkAt Q U home i) (u : ℕ), g.b B.val < g.b A ∧ g.live Q B.val l ∧
    g.full A l u ∧ g.full B.val l u ∧ m.visit B.val l ≤ u ∧ m.err A l u = c.y

def cover (A : M) (x : Row × ℕ) : Prop :=
  g.live Q A x.1 ∧ m.visit A x.1 ≤ x.2 ∧ x.2+1 ≤ g.finish A x.1

def refineAt : Refinement ℝ M Row where
  Atom := Row × ℕ
  start A := d.r*g.b A/4
  cells := cs
  direct A l c := ¬ Smaller g m Q U home i A l c
  atoms := edges g.rows N
  size := cost m.arc
  row := Prod.fst
  atCell A x := pick (cs A) (m.err A x.1 (x.2+1))
  present := cover g m Q

local notation "P" => g.MarkAt Q U home i
local notation "S" => g.slice Q U home i d (refineAt g m d cs N Q U home)

variable {θ L : ℝ}
theorem coveredSlot (geo : g.Geometry m θ d.r) (w : Windows g m d cs)
    (A : P) {l : Row} (la : g.live Q A.val l) {c : Cell ℝ} (mc : c ∈ cs A.val)
    (dir : ¬ Smaller g m Q U home i A.val l c) {s p t : ℕ}
    (br : Bracket (m.err A.val l) (m.visit A.val l) (g.finish A.val l) c s p t)
    (j : ℕ) (sj : s ≤ j) (jt : j < t) : (S).slot A l c (l,j) := by
  obtain ⟨vs,sp,pt,tf,_,yp,ht,mid⟩ := br
  have ma := (g.markInfo Q U home i A).1
  have ap := (geo.delay _ ma _ la.1).1
  have mem : cover g m Q A.val (l,j) := ⟨la,vs.trans sj,by dsimp; omega⟩
  refine ⟨⟨⟨mem,?rem⟩,rfl⟩,?cell⟩
  case rem =>
    intro B cov
    change P at B
    change cover g m Q B.val (l,j) at cov
    change g.b A.val ≤ g.b B.val
    obtain ⟨lb,bj,jb⟩ := cov
    dsimp only at lb bj jb
    by_contra! bad
    have mb := (g.markInfo Q U home i B).1
    obtain ⟨v,f⟩ := w.events _ ma c mc _ mb _ lb.1
    have bp := (geo.delay _ mb _ lb.1).1
    have left : m.visit B.val l ≤ s := by
      by_contra! n
      obtain ⟨lo,hi⟩ := mid _ n (bj.trans_lt jt)
      exact v.elim lo.not_ge hi.not_ge
    have right : t ≤ g.finish B.val l := by
      by_contra! n
      obtain ⟨lo,hi⟩ := mid _ (by omega : s < g.finish B.val l) n
      exact f.elim lo.not_ge hi.not_ge
    exact dir ⟨B,p,bad,lb,⟨la.1,by omega,by omega⟩,⟨lb.1,by omega,by omega⟩,by omega,yp⟩
  case cell =>
    apply pick_eq (w.chain _ ma) mc
    rcases (show j+1 ≤ t by omega).eq_or_lt with e|lt
    · rw [e,ht]
      obtain ⟨_,a,b,_⟩ := (w.chain _ ma).props.2.2.2 c mc
      exact ⟨a.trans b,le_rfl⟩
    · have y := mid (j+1) (by omega) lt
      exact ⟨y.1,y.2.le⟩

theorem runEdges (A : P) (l : Row) (c : Cell ℝ) (s k : ℕ)
    (ok : ∀ j, s ≤ j → j < s+k → (S).slot A l c (l,j))
    (lip : ∀ j, s ≤ j → j < s+k → m.err A.val l (j+1) - m.err A.val l j ≤
      m.arc l (j+1) - m.arc l j) :
    (S).Run A l c (m.err A.val l s) (m.err A.val l (s+k)) (strip l s k) := by
  induction k generalizing s with
  | zero => exact .nil _
  | succ k ih =>
    rw [strip,List.range'_succ,List.map_cons,show s + k.succ = s+1+k by omega]
    exact .step (ok s le_rfl (by omega)) (lip s le_rfl (by omega))
      (ih (s+1) (fun j a b => ok j (by omega) (by omega))
        (fun j a b => lip j (by omega) (by omega)))

theorem firstHits (h : g.LocalData Q home d) (geo : g.Geometry m θ d.r)
    (w : Windows g m d cs) (nr : g.rows.Nodup)
    (ends : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, g.finish A l ≤ N)
    (length : tot g.rows (fun l => m.arc l N - m.arc l 0) ≤ L) :
    g.FirstHits Q m U home i d (refineAt g m d cs N Q U home) L := by
  classical
  refine ⟨nr.product List.nodup_range,?_,(edgeSum g.rows N m.arc).le.trans length,?_,?_,
    fun A => w.chain _ (g.markInfo Q U home i A).1,?_,?_,?_⟩
  · intro x _
    exact sub_nonneg.mpr (geo.mono x.1 x.2 _ (Nat.le_succ _))
  · intro x _
    refine ⟨x.2,?_⟩
    intro A ha
    change cover g m Q A.val x at ha
    have start := (geo.delay _ (g.markInfo Q U home i A).1 _ ha.1.1).1
    exact ⟨⟨ha.1.1,start.trans ha.2.1,(Nat.le_succ _).trans ha.2.2⟩,ha.2.1⟩
  · intro A; change 4*(d.r*g.b A.val/4) = _; ring
  · intro A c mc e _
    exact w.bands _ (g.markInfo Q U home i A).1 c mc _ (g.keyInfo Q U home i d h e).1
  · intro A l ml c mc direct
    have ma := (g.markInfo Q U home i A).1
    have la : g.live Q A.val l := of_decide_eq_true (List.mem_filter.mp ml).2
    obtain ⟨s,p,t,br⟩ := w.pass _ ma _ la.1 c mc
    have slot := coveredSlot g m d cs N Q U home i geo w A la mc direct br
    obtain ⟨vs,sp,pt,tf,es,_,et,_⟩ := br
    have stop := ends _ ma _ la.1
    have run := runEdges g m d cs N Q U home i A l c s (t-s)
      (fun j a b => slot j a (by omega))
      (fun j a b => w.step _ ma _ la.1 j (by omega) (by omega))
    rw [show s+(t-s) = t by omega,es,et] at run
    exact ⟨_,strip_sub (h.witnessRows _ ma _ la.1) (by omega : s+(t-s) ≤ N),run⟩
  · intro A l _ c _ n
    exact not_not.mp n
end HitSlice
