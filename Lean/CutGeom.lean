/- Lemma 7, lines 615–648. Charges are computed from the original
   list of marks, physical rows and closed time intervals. -/
import Height

open Lean.Grind Std Cross Height Height.Initial
set_option maxHeartbeats 1200000
namespace CutGeom
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {X Row I : Type} {Q T cap top : R}

noncomputable def tally (xs : List X) (p : X → Prop) : R :=
  tot xs (fun x => takeIf (p x) 1)

theorem tallyPos (xs : List X) (p : X → Prop) : 0 ≤ (tally xs p : R) :=
  sumPos xs (fun _ _ => posTake (by grind))

theorem tallyMono {xs : List X} {p q : X → Prop} (h : ∀ x ∈ xs, p x → q x) :
    (tally xs p : R) ≤ tally xs q := by
  apply Cross.mono
  intro x mx
  have := h x mx
  unfold takeIf
  split <;> split <;> grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem totMap (xs : List X) (f : X → Row) (g : Row → R) :
    tot (xs.map f) g = tot xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun r => g (f x) + r) ih

theorem totCong {xs : List X} {f g : X → R} (h : ∀ x ∈ xs, f x = g x) :
    tot xs f = tot xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Cross.cons,Cross.cons,h x List.mem_cons_self,
      ih (fun y my => h y (List.mem_cons_of_mem _ my))]

/-- Peel off exactly the objects at the largest affected scale. -/
private theorem peel (xs : List X) (b : X → R) (hit : X → Row → Prop)
    (rows : List Row) (a : R) (large : ∀ x ∈ xs, (∃ l ∈ rows, hit x l) → b x ≤ a)
    (p : X → Bool) (test : ∀ x, p x = true ↔ b x < a) :
    tot xs (fun x => b x * tally rows (hit x)) =
      tot (rows.map (fun l => (tally xs (fun x => b x = a ∧ hit x l) : R)))
        (fun n => a*n) +
      tot (xs.filter p) (fun x => b x * tally rows (hit x)) := by
  rw [totMap]
  unfold tally
  simp only [← Cross.times]
  rw [Cross.swap rows xs]
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    have bound := large x List.mem_cons_self
    have rest := ih (fun y m => large y (List.mem_cons_of_mem _ m))
    rw [Cross.cons,Cross.cons,rest,List.filter_cons]
    by_cases sm : b x < a
    · have ne : b x ≠ a := by grind
      rw [ite_eq_left ((test x).mpr sm),Cross.cons]
      simp only [ne,false_and,takeIf,↓reduceIte]
      rw [Cross.zero rows (f := fun _ => a*0) (fun _ _ => by grind)]
      grind
    · rw [ite_eq_right (mt (test x).mp sm)]
      by_cases eq : b x = a
      · simp only [eq,true_and]; grind
      · have no : ∀ l ∈ rows, ¬hit x l := fun l m h => by
          have := bound ⟨l,m,h⟩
          grind
        rw [Cross.zero rows (f := fun l => b x * takeIf (hit x l) 1)
              (fun l m => by simp [takeIf,no l m]; grind),
            Cross.zero rows (f := fun l => a * takeIf (b x = a ∧ hit x l) 1)
              (fun l m => by simp [takeIf,eq]; grind)]
        grind

/-- No ordering, preselected layers or inequality on total cost is input.
    Equal scales are grouped, with one entry per inspected row. -/
theorem layers (xs : List X) (b : X → R) (hit : X → Row → Prop)
    (rows : List Row) (pq : 0 ≤ Q) (pt : 0 ≤ top) (pop : countR rows ≤ T)
    (pos : ∀ x ∈ xs, 0 ≤ b x)
    (gap : ∀ x ∈ xs, ∀ y ∈ xs, b x < b y → 2*b x ≤ b y)
    (fit : ∀ x ∈ xs, ∀ l ∈ rows, hit x l → Q*b x ≤ top)
    (lim : ∀ l ∈ rows, ∀ a, tally xs (fun x => b x = a ∧ hit x l) ≤ cap) :
    Layers Q T cap top (tot xs (fun x => b x * tally rows (hit x))) := by
  classical
  suffices aux : ∀ n, ∀ ys : List X, ys.length ≤ n → ys.Sublist xs →
      ∀ z, 0 ≤ z → (∀ x ∈ ys, ∀ l ∈ rows, hit x l → Q*b x ≤ z) →
      Layers Q T cap z (tot ys (fun x => b x * tally rows (hit x))) by
    exact aux xs.length xs (Nat.le_refl _) (List.Sublist.refl _) top pt fit
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys len sub z pz ok
    let active := fun x => ∃ l ∈ rows, hit x l
    by_cases ne : ∃ x, x ∈ ys ∧ active x
    · obtain ⟨y,my,⟨l,ml,hy⟩,big⟩ := Transfer.maxOnList b active ys ne
      have fy := ok y my l ml hy
      have py := pos y (sub.subset my)
      let p := fun x => decide (b x < b y)
      have test : ∀ x, p x = true ↔ b x < b y := fun _ => decide_eq_true_iff
      let tail := ys.filter p
      have shorter : tail.length < ys.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨y,my,mt (test y).mp (by grind)⟩
      have st : tail.Sublist ys := List.filter_sublist
      have small : ∀ x ∈ tail, 2*b x ≤ b y := fun x mx =>
        gap x (sub.subset (st.subset mx)) y (sub.subset my)
          ((test x).mp (List.mem_filter.mp mx).2)
      obtain ⟨w,pw,half,below⟩ : ∃ w, 0 ≤ w ∧ 2*w ≤ Q*b y ∧ ∀ x ∈ tail, Q*b x ≤ w := by
        by_cases ex : ∃ x, x ∈ tail ∧ True
        · obtain ⟨x,mx,_,best⟩ := Transfer.maxOnList b (fun _ => True) tail ex
          have prod := OrderedRing.mul_le_mul_of_nonneg_left (small x mx) pq
          exact ⟨Q*b x,OrderedRing.mul_nonneg pq (pos x (sub.subset (st.subset mx))),
            by grind, fun v mv => OrderedRing.mul_le_mul_of_nonneg_left (best v mv trivial) pq⟩
        · have nn := OrderedRing.mul_nonneg pq py
          exact ⟨0,by grind,by grind,fun x mx => False.elim (ex ⟨x,mx,trivial⟩)⟩
      rw [peel ys b hit rows (b y) big p test]
      refine Layers.step py fy half ?_ ?_
        (ih tail.length (by omega) tail (Nat.le_refl _) (st.trans sub) w pw
          (fun x m _ _ _ => below x m))
      · unfold countR; rw [totMap]; exact pop
      · intro v mv
        obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mv
        refine ⟨tallyPos _ _, le_trans ?_ (lim r mr (b y))⟩
        exact Slice.subSum _ sub (fun _ _ => posTake (by grind))
    · rw [Cross.zero ys (fun x mx => by
        unfold tally
        rw [Cross.zero rows (fun l ml => by
          have hn : ¬hit x l := fun h => ne ⟨x,mx,l,ml,h⟩
          simp [takeIf,hn])]
        grind)]
      exact Layers.empty pz

#print axioms layers


/-- Times are ranks in the finite ordered set of births and full ends.
    The same physical row list is tested at every birth. -/
structure Scene (R M E Row : Type) where
  marks : List M
  labels : List E
  b : M → R
  be : E → R
  birth : M → Nat
  uses : M → E
  owner : E → Row
  rows : List Row
  H : R
  dist : M → Row → R
  witnesses : M → List Row
  finish : M → Row → Nat
  hidden : M → Row → Prop

namespace Scene
variable {M E : Type} (g : Scene R M E Row) (Q : R)

noncomputable def ball (C : M) : List Row := by
  classical
  exact g.rows.filter (fun l => decide (g.dist C l ≤ 10*g.H*g.b C))

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem inBall {C : M} {l : Row} :
    l ∈ g.ball C ↔ l ∈ g.rows ∧ g.dist C l ≤ 10*g.H*g.b C := by
  classical
  simp [ball]

def full (A : M) (l : Row) (u : Nat) : Prop :=
  l ∈ g.witnesses A ∧ g.birth A ≤ u ∧ u ≤ g.finish A l

def test (A : M) (l : Row) (C : M) : Prop :=
  l ∈ g.ball C ∧ Q*g.b A ≤ g.b C ∧ g.full A l (g.birth C)

/-- The first matching mark in the original list owns this loss.
    This includes arbitrary ties and does not require sorted marks. -/
noncomputable def cause (A : M) (l : Row) : Option M := by
  classical
  exact g.marks.find? (fun C => decide (g.test Q A l C))

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem causeSome {A C : M} {l : Row} (h : g.cause Q A l = some C) :
    C ∈ g.marks ∧ g.test Q A l C := by
  classical
  unfold cause at h
  have found := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true found⟩

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem causeNone {A : M} {l : Row} :
    g.cause Q A l = none ↔ ∀ C ∈ g.marks, ¬g.test Q A l C := by
  classical
  simp [cause,List.find?_eq_none]

def charged (C A : M) (l : Row) : Prop :=
  ¬g.hidden A l ∧ g.cause Q A l = some C

def live (A : M) (l : Row) : Prop :=
  l ∈ g.witnesses A ∧ ¬g.hidden A l ∧ g.cause Q A l = none

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem liveAvoid {A C : M} {l : Row} (surv : g.live Q A l)
    (mc : C ∈ g.marks) (inspect : l ∈ g.ball C) (small : Q*g.b A ≤ g.b C)
    (lo : g.birth A ≤ g.birth C) (hi : g.birth C ≤ g.finish A l) : False :=
  (g.causeNone Q).mp surv.2.2 C mc ⟨inspect,small,surv.1,lo,hi⟩

/- Lines 691–695. Only the smaller segment needs to have survived. -/
omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem earlier {A B : M} {l : Row} {u : Nat} (ma : A ∈ g.marks)
    (surv : g.live Q B l) (atA : g.birth A ≤ u) (atB : u ≤ g.finish B l)
    (small : Q*g.b B ≤ g.b A) (row : l ∈ g.rows)
    (near : g.dist A l ≤ 10*g.H*g.b A) : g.birth A < g.birth B := by
  by_cases h : g.birth B ≤ g.birth A
  · exact False.elim (g.liveAvoid Q surv ma (g.inBall.mpr ⟨row,near⟩) small h (by omega))
  · omega

noncomputable def initial : Initial R where
  Mark := M
  Label := E
  marks := g.marks
  labels := g.labels
  b := g.b
  be := g.be
  hidden A := tally (g.witnesses A) (g.hidden A)
  removed C A := tally (g.ball C) (g.charged Q C A)

variable {T c F : R}
def fullCount (c : R) : Prop :=
  ∀ l ∈ g.rows, ∀ a u, tally g.marks (fun A => g.b A = a ∧ g.full A l u) ≤ c

theorem atBirth (pq : 0 ≤ Q) (pos : ∀ A ∈ g.marks, 0 ≤ g.b A)
    (gap : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.b A < g.b B → 2*g.b A ≤ g.b B)
    (mult : g.fullCount c) (C : M) (mc : C ∈ g.marks)
    (pop : countR (g.ball C) ≤ T) :
    Layers Q T c (g.b C) ((g.initial Q).cutCost C) := by
  apply layers g.marks g.b (g.charged Q C) (g.ball C) pq (pos C mc) pop pos gap
  · intro A _ l _ h
    exact (g.causeSome Q h.2).2.2.1
  · intro l ml a
    apply le_trans _ (mult l (g.inBall.mp ml).1 a (g.birth C))
    apply tallyMono
    intro A _ h
    exact ⟨h.1,(g.causeSome Q h.2.2).2.2.2⟩

#print axioms atBirth
#print axioms earlier


/-- The closed hull of exactly the specified users. Empty sets produce
    no support. In particular this also works for singleton labels. -/
def hull (P : M → Prop) (v : Nat) : Prop :=
  ∃ A ∈ g.marks, ∃ B ∈ g.marks, P A ∧ P B ∧ g.birth A ≤ v ∧ v ≤ g.birth B

def support (e : E) := g.hull (fun A => g.uses A = e)

def cuts (e : E) (C : M) : Prop :=
  g.owner e ∈ g.ball C ∧ Q*g.be e ≤ g.b C ∧ g.support e (g.birth C)

noncomputable def before (e : E) (u : Nat) : List M := by
  classical
  exact g.marks.filter (fun C => decide (g.cuts Q e C ∧ g.birth C < u))

/-- The key of a split label is (parent, last cut strictly to the left).
    Ties use the list order, even if several marks inspect the same row. -/
noncomputable def ticket (e : E) (u : Nat) : Option M :=
  (g.before Q e u).maxOn? g.birth

def part (keep : M → Prop) (e : E) (o : Option M) :=
  g.hull (fun A => g.uses A = e ∧ keep A ∧ g.ticket Q e (g.birth A) = o)

section OrderOnly
omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem memBefore {e : E} {u : Nat} {C : M} :
    C ∈ g.before Q e u ↔ C ∈ g.marks ∧ g.cuts Q e C ∧ g.birth C < u := by
  classical
  simp [before]

theorem ticketSome {e : E} {u : Nat} {C : M} (h : g.ticket Q e u = some C) :
    C ∈ g.marks ∧ g.cuts Q e C ∧ g.birth C < u :=
  (g.memBefore Q).mp (List.maxOn?_mem h)

theorem ticketDiff {e : E} {u v : Nat} {C : M}
    (mc : C ∈ g.marks) (cut : g.cuts Q e C) (lo : u ≤ g.birth C) (hi : g.birth C < v) :
    g.ticket Q e u ≠ g.ticket Q e v := by
  intro eq
  have mem : C ∈ g.before Q e v := (g.memBefore Q).mpr ⟨mc,cut,hi⟩
  have best := List.le_apply_get_maxOn?_of_mem (f := g.birth) mem
  let D := ((g.before Q e v).maxOn? g.birth).get (List.isSome_maxOn?_of_mem mem)
  have win : g.ticket Q e v = some D := (Option.some_get _).symm
  have low := (g.ticketSome Q (eq.trans win)).2.2
  change g.birth C ≤ g.birth D at best
  omega

/-- Exact split criterion, so no new copies can be introduced between
    cuts even if arbitrary intermediate users are discarded. -/
theorem samePiece {e : E} {u v : Nat} (uv : u ≤ v) :
    g.ticket Q e u = g.ticket Q e v ↔
      ∀ C ∈ g.marks, g.cuts Q e C → ¬(u ≤ g.birth C ∧ g.birth C < v) := by
  classical
  constructor
  · exact fun eq C mc cut h => g.ticketDiff Q mc cut h.1 h.2 eq
  · intro h
    unfold ticket before
    apply congrArg (fun xs : List M => xs.maxOn? g.birth)
    apply List.filter_congr
    intro C mc
    by_cases cut : g.cuts Q e C
    · have no := h C mc cut
      have iff' : g.birth C < u ↔ g.birth C < v := by omega
      simp [cut,iff']
    · simp [cut]

theorem partSub {e : E} {v : Nat} {keep : M → Prop} {o : Option M}
    (h : g.part Q keep e o v) : g.support e v := by
  obtain ⟨A,ma,B,mb,ha,hb,left,right⟩ := h
  exact ⟨A,ma,B,mb,ha.1,hb.1,left,right⟩

theorem ownPart {A : M} (m : A ∈ g.marks) {keep : M → Prop} (ka : keep A) :
    g.part Q keep (g.uses A) (g.ticket Q (g.uses A) (g.birth A)) (g.birth A) :=
  ⟨A,m,A,m,⟨rfl,ka,rfl⟩,⟨rfl,ka,rfl⟩,Nat.le_refl _,Nat.le_refl _⟩

end OrderOnly

/-- Used labels have their users' scales and all births at one time
    have the same scale. The cut itself cannot be an endpoint user. -/
theorem partAvoid (large : 1 < Q) (pos : ∀ A ∈ g.marks, 0 < g.b A)
    (scale : ∀ A ∈ g.marks, g.be (g.uses A) = g.b A)
    (one : ∀ A ∈ g.marks, ∀ C ∈ g.marks, g.birth A = g.birth C → g.b A = g.b C)
    {e : E} {keep : M → Prop} {o : Option M} {C : M} (mc : C ∈ g.marks)
    (inspect : g.owner e ∈ g.ball C) (small : Q*g.be e ≤ g.b C)
    (h : g.part Q keep e o (g.birth C)) : False := by
  have cut : g.cuts Q e C := ⟨inspect,small,g.partSub Q h⟩
  obtain ⟨A,ma,B,mb,ha,hb,left,right⟩ := h
  have ne : g.birth B ≠ g.birth C := by
    intro eq
    have same := one B mb C mc eq
    have price := scale B mb
    rw [hb.1] at price
    have big := OrderedRing.mul_lt_mul_of_pos_right large (pos B mb)
    grind
  exact g.ticketDiff Q mc cut left (by omega) (ha.2.2.trans hb.2.2.symm)

#print axioms samePiece
#print axioms partAvoid


/-- A list with at most one match pays exactly one copy iff inhabited. -/
theorem uniqueSum (xs : List X) (nd : xs.Nodup) (P : X → Prop)
    {v : R} (pos : 0 ≤ v) (uniq : ∀ x ∈ xs, ∀ y ∈ xs, P x → P y → x = y) :
    tot xs (fun x => takeIf (P x) v) = takeIf (∃ x ∈ xs, P x) v := by
  by_cases ex : ∃ x ∈ xs, P x
  · rw [show takeIf (∃ x ∈ xs, P x) v = v by simp [takeIf,ex]]
    apply le_antisymm
    · apply Cross.payOnce xs _ _ pos nd
      · intro x _; unfold takeIf; split <;> grind
      · intro x mx y my hx hy
        apply uniq x mx y my
        · by_cases p : P x
          · exact p
          · simp [takeIf,p] at hx
        · by_cases p : P y
          · exact p
          · simp [takeIf,p] at hy
    · obtain ⟨x,mx,px⟩ := ex
      have h := oneTerm xs (f := fun z => takeIf (P z) v) (fun _ _ => posTake pos) mx
      simpa [takeIf,px] using h
  · rw [Cross.zero xs (fun x mx => by
          have hx : ¬P x := fun h => ex ⟨x,mx,h⟩
          simp [takeIf,hx])]
    simp [takeIf,ex]

variable {s : I → Height.Slice R} (k : (g.initial Q).Links s) (is : List I)

/-- An encoding of the actual pairs (old label, left cut) in the
    downstream slices. It is enough to enumerate a subset of used keys.
    No cardinality or cost comparison is part of the encoding. -/
structure Encoding : Prop where
  once : ∀ i ∈ is, (s i).plan.labels.Nodup
  old : ∀ i ∈ is, ∀ d ∈ (s i).plan.labels,
    k.parent i d ∈ g.labels ∧ (s i).plan.be d = g.be (k.parent i d) ∧
    k.home (k.parent i d) = i
  used : ∀ i ∈ is, ∀ d ∈ (s i).plan.labels,
    ∃ A ∈ g.marks, g.uses A = k.parent i d ∧
      g.ticket Q (k.parent i d) (g.birth A) = k.source i d
  key : ∀ i ∈ is, ∀ d ∈ (s i).plan.labels, ∀ f ∈ (s i).plan.labels,
    k.parent i d = k.parent i f → k.source i d = k.source i f → d = f

def issued (C : M) (e : E) (i : I) (d : (s i).Label) : Prop :=
  k.parent i d = e ∧ k.source i d = some C

def hasCopy (C : M) (e : E) : Prop :=
  ∃ i ∈ is, ∃ d ∈ (s i).plan.labels, g.issued Q k C e i d

def copies (C : M) (e : E) (l : Row) : Prop :=
  g.owner e = l ∧ g.hasCopy Q k is C e

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem actualCut (enc : g.Encoding Q k is) {C : M} {e : E}
    (h : g.hasCopy Q k is C e) : C ∈ g.marks ∧ g.cuts Q e C := by
  obtain ⟨i,mi,d,md,rfl,src⟩ := h
  obtain ⟨A,_,_,ticket⟩ := enc.used i mi d md
  have m := g.ticketSome Q (ticket.trans src)
  exact ⟨m.1,m.2.1⟩

/-- Reindex the dependent double sum of actual extra copies. This is an
    equality, so empty pieces, skipped cuts and tied births cost nothing
    unless an actual nonempty copy used their key. -/
theorem extraEq (enc : g.Encoding Q k is) (nd : is.Nodup) (nr : g.rows.Nodup)
    (nl : g.labels.Nodup) (pos : ∀ e ∈ g.labels, 0 ≤ g.be e) (C : M) :
    (g.initial Q).extra k is C =
      tot g.labels (fun e => g.be e * tally (g.ball C) (g.copies Q k is C e)) := by
  let entry := fun (e : E) i (d : (s i).Label) => takeIf (g.issued Q k C e i d) (g.be e)
  have expand : (g.initial Q).extra k is C =
      tot g.labels (fun e => tot is (fun i => tot (s i).plan.labels (entry e i))) := by
    rw [Cross.swap g.labels is]
    apply totCong
    intro i mi
    rw [Cross.swap g.labels (s i).plan.labels]
    apply totCong
    intro d md
    obtain ⟨me,sz,_⟩ := enc.old i mi d md
    let P : E → Prop := fun e => g.issued Q k C e i d
    have replace : tot g.labels (fun e => entry e i d) =
        tot g.labels (fun e => takeIf (P e) (g.be (k.parent i d))) := by
      apply totCong
      intro e _
      by_cases h : P e
      · have eq : k.parent i d = e := h.1
        subst e; rfl
      · simp [entry,show ¬g.issued Q k C e i d from h,takeIf,h]
    have iff' : (∃ e ∈ g.labels, P e) ↔ k.source i d = some C :=
      ⟨fun ⟨_,_,h⟩ => h.2,fun h => ⟨_,me,rfl,h⟩⟩
    rw [replace,uniqueSum _ nl P (pos _ me) (fun _ _ _ _ h h' => h.1.symm.trans h'.1),
      propext iff',sz]
    rfl
  rw [expand]
  apply totCong
  intro e me
  let P := fun i => ∃ d ∈ (s i).plan.labels, g.issued Q k C e i d
  have byClass : tot is (fun i => tot (s i).plan.labels (entry e i)) =
      tot is (fun i => takeIf (P i) (g.be e)) := by
    apply totCong
    intro i mi
    apply uniqueSum _ (enc.once i mi) _ (pos e me)
    intro d md f mf hd hf
    exact enc.key i mi d md f mf (hd.1.trans hf.1.symm) (hd.2.trans hf.2.symm)
  have only : ∀ i ∈ is, P i → k.home e = i := by
    intro i mi h
    obtain ⟨d,md,hd⟩ := h
    exact (congrArg k.home hd.1.symm).trans (enc.old i mi d md).2.2
  have nr' : (g.ball C).Nodup := List.filter_sublist.nodup nr
  rw [byClass,uniqueSum _ nd P (pos e me)
        (fun i mi j mj hi hj => (only i mi hi).symm.trans (only j mj hj))]
  unfold tally
  rw [uniqueSum _ nr' _ (show (0:R) ≤ 1 by grind)
        (fun _ _ _ _ h h' => h.1.symm.trans h'.1)]
  have eq : (∃ l ∈ g.ball C, g.copies Q k is C e l) ↔ ∃ i ∈ is, P i := by
    constructor
    · exact fun ⟨_,_,_,h⟩ => h
    · intro h
      exact ⟨_,(g.actualCut Q k is enc h).2.1,rfl,h⟩
  rw [propext eq]
  unfold takeIf
  split <;> grind
#print axioms extraEq


/-- Exactly the original support multiplicity in hypothesis 3. -/
def overlap (F : R) : Prop :=
  ∀ l ∈ g.rows, ∀ a v,
    tally g.labels (fun e => g.be e = a ∧ g.owner e = l ∧ g.support e v) ≤ F

theorem newCopies (pq : 0 ≤ Q) (enc : g.Encoding Q k is) (nd : is.Nodup)
    (nr : g.rows.Nodup) (nl : g.labels.Nodup) (pos : ∀ e ∈ g.labels, 0 ≤ g.be e)
    (gap : ∀ e ∈ g.labels, ∀ f ∈ g.labels, g.be e < g.be f → 2*g.be e ≤ g.be f)
    (mult : g.overlap F) (C : M) (pc : 0 ≤ g.b C) (pop : countR (g.ball C) ≤ T) :
    Layers Q T F (g.b C) ((g.initial Q).extra k is C) := by
  rw [g.extraEq Q k is enc nd nr nl pos C]
  apply layers g.labels g.be (g.copies Q k is C) (g.ball C) pq pc pop pos gap
  · intro e _ _ _ h
    exact (g.actualCut Q k is enc h.2).2.2.1
  · intro l ml a
    apply le_trans _ (mult l (g.inBall.mp ml).1 a (g.birth C))
    apply tallyMono
    intro e _ h
    exact ⟨h.1,h.2.1,(g.actualCut Q k is enc h.2.2).2.2.2⟩

/-- Both bounds are instantiated directly in Height.Initial.Cuts. The
    excursion input concerns only the first, hidden-displacement pass. -/
theorem assemble {U L r γ : R} (hp : Height.Params U r γ T c F Q)
    (enc : g.Encoding Q k is) (nd : is.Nodup) (nr : g.rows.Nodup)
    (nm : g.marks.Nodup) (nl : g.labels.Nodup)
    (pos : ∀ A ∈ g.marks, 0 ≤ g.b A)
    (gap : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.b A < g.b B → 2*g.b A ≤ g.b B)
    (used : ∀ e ∈ g.labels, ∃ A ∈ g.marks, g.b A = g.be e)
    (pop : ∀ C ∈ g.marks, countR (g.ball C) ≤ T)
    (mult : g.fullCount c) (supp : g.overlap F)
    (exc : tot g.marks (fun A => g.b A * tally (g.witnesses A) (g.hidden A)) ≤ L)
    (retain : ∀ A ∈ g.marks, 2*(g.initial Q).lost A ≤ U →
      ∃ i ∈ is, ∃ B ∈ (s i).marks, k.orig i B = A ∧ (s i).plan.b B = g.b A) :
    (g.initial Q).Cuts k is U L T c F Q := by
  have pq : 0 ≤ Q := by have := hp.qpos; grind
  have pe : ∀ e ∈ g.labels, 0 ≤ g.be e := by
    intro e me
    obtain ⟨A,ma,eq⟩ := used e me
    rw [← eq]; exact pos A ma
  have ge : ∀ e ∈ g.labels, ∀ f ∈ g.labels, g.be e < g.be f → 2*g.be e ≤ g.be f := by
    intro e me f mf
    obtain ⟨A,ma,ea⟩ := used e me
    obtain ⟨B,mb,eb⟩ := used f mf
    rw [← ea,← eb]; exact gap A ma B mb
  refine ⟨nm,nd,pos,pe,?_,exc,hp.rows,hp.mult,hp.overlap,?_,?_,retain,enc.old,?_,?_⟩
  · intro A _
    have ph : 0 ≤ (g.initial Q).hidden A := tallyPos _ _
    have pd : 0 ≤ tot (g.initial Q).marks (fun C => (g.initial Q).removed C A) :=
      sumPos _ (fun _ _ => tallyPos _ _)
    unfold Initial.lost
    grind
  · exact fun C m => g.atBirth Q pq pos gap mult C m (pop C m)
  · exact fun C m => g.newCopies Q k is pq enc nd nr nl pe ge supp C (pos C m) (pop C m)
  · intro i mi d md C h
    exact (g.actualCut Q k is enc (C := C) (e := k.parent i d) ⟨i,mi,d,md,rfl,h⟩).1
  · intro i mi d md f mf hd hf eq
    exact enc.key i mi d md f mf eq (hd.trans hf.symm)

#print axioms newCopies
#print axioms assemble


private theorem tallyPerm {xs ys : List X} (p : X → Prop) (h : xs.Perm ys) :
    (tally xs p : R) = tally ys p := by
  unfold tally
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [Cross.cons,Cross.cons,ih]
  | swap => simp only [Cross.cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

/-- Packing on a single row in assigned-length coordinates, without
    assuming the marks were supplied in the order of their visits. -/
theorem packLine (xs : List X) (nd : xs.Nodup) (P : X → Prop) (x : X → R)
    (lo hi d : R) (ok : lo ≤ hi) (pd : 0 ≤ d)
    (fit : ∀ z ∈ xs, P z → lo ≤ x z ∧ x z ≤ hi)
    (sep : ∀ y ∈ xs, ∀ z ∈ xs, P y → P z → y ≠ z → x y ≤ x z → x y + d ≤ x z) :
    tally xs P * d ≤ hi + d - lo := by
  classical
  let cmp := fun y z => decide (x y ≤ x z)
  have order := List.pairwise_mergeSort (le := cmp)
    (by intro a b c; simp [cmp]; grind) (by intro a b; simp [cmp]; grind) xs
  have perm := List.mergeSort_perm xs cmp
  rw [← tallyPerm P perm]
  suffices aux : ∀ ys : List X, ys ⊆ xs → ys.Nodup →
      ys.Pairwise (fun y z => cmp y z = true) →
      ∀ u, u ≤ hi+d → (∀ y ∈ ys, P y → u ≤ x y) → tally ys P * d ≤ hi+d-u by
    exact aux _ (fun _ m => perm.mem_iff.mp m) (perm.nodup_iff.mpr nd)
      order lo (by grind) (fun y m p => (fit y (perm.mem_iff.mp m) p).1)
  intro ys
  induction ys with
  | nil =>
    intro _ _ _ u pu _
    unfold tally
    rw [Cross.nil]; grind
  | cons y ys ih =>
    intro sub nod ord u pu floor
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nod
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp ord
    have inc : ys ⊆ xs := fun _ m => sub (List.mem_cons_of_mem _ m)
    have my : y ∈ xs := sub List.mem_cons_self
    have step := ih inc rest sorted
    rw [show (tally (y::ys) P : R) = takeIf (P y) 1 + tally ys P by rfl]
    by_cases py : P y
    · have lower := floor y List.mem_cons_self py
      have upper := (fit y my py).2
      have h := step (x y+d) (by grind) (by
        intro z mz pz
        have ne : y ≠ z := fun e => fresh (e ▸ mz)
        exact sep y my z (inc mz) py pz ne (of_decide_eq_true (first z mz)))
      rw [show takeIf (P y) (1:R) = 1 by simp [takeIf,py]]
      grind
    · have h := step u pu (fun z m => floor z (List.mem_cons_of_mem _ m))
      rw [show takeIf (P y) (1:R) = 0 by simp [takeIf,py]]
      grind

/-- Row coordinates and projected distances. The projection triangle
    compares two visits at the earlier depth. The disjunction expresses
    the absolute difference of two cumulative lengths. -/
structure Motion (R M Row : Type) where
  arc : Row → Nat → R
  visit : M → Row → Nat
  err : M → Row → Nat → R
  sep : M → M → R

variable (m : Motion R M Row) {θ r : R}

structure Geometry (θ r : R) : Prop where
  positive : ∀ A ∈ g.marks, 0 < g.b A
  mono : ∀ l u v, u ≤ v → m.arc l u ≤ m.arc l v
  delay : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A,
    g.birth A ≤ m.visit A l ∧ m.visit A l ≤ g.finish A l ∧
    m.arc l (m.visit A l) - m.arc l (g.birth A) ≤ g.H*g.b A
  post : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, ∀ u,
    m.visit A l ≤ u → u ≤ g.finish A l → m.err A l u ≤ r*g.b A
  apart : ∀ A ∈ g.marks, ∀ B ∈ g.marks, A ≠ B → g.b A = g.b B →
    g.birth A ≤ g.birth B → θ*g.b A < m.sep A B
  project : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.birth A ≤ g.birth B →
    ∀ l u v, g.birth A ≤ u → g.birth B ≤ v →
      m.sep A B ≤ m.err A l u + m.err B l v + (m.arc l v - m.arc l u) ∨
      m.sep A B ≤ m.err A l u + m.err B l v + (m.arc l u - m.arc l v)

/-- Two close positions on the same row at one scale are separated in
    assigned length, independent of the ordering of visits and births. -/
theorem space (geo : g.Geometry m θ r) (pr : 4*r ≤ θ)
    {A B : M} {l : Row} {u v : Nat} (ma : A ∈ g.marks) (mb : B ∈ g.marks)
    (ne : A ≠ B) (eq : g.b A = g.b B) (au : g.birth A ≤ u) (bv : g.birth B ≤ v)
    (a : m.err A l u ≤ r*g.b A) (b : m.err B l v ≤ r*g.b B)
    (ord : m.arc l u ≤ m.arc l v) :
    2*m.arc l u + θ*g.b A < 2*m.arc l v := by
  have bound := OrderedRing.mul_le_mul_of_nonneg_right pr
    (show 0 ≤ g.b A by have := geo.positive A ma; grind)
  by_cases time : g.birth A ≤ g.birth B
  · have far := geo.apart A ma B mb ne eq time
    have close := geo.project A ma B mb time l u v au bv
    grind
  · have rev : g.birth B ≤ g.birth A := by omega
    have far := geo.apart B mb A ma (Ne.symm ne) eq.symm rev
    have close := geo.project B mb A ma rev l v u bv au
    grind

theorem postUnique (geo : g.Geometry m θ r) (pr : 4*r ≤ θ) (pt : 0 < θ)
    {A B : M} {l : Row} {u : Nat} (ma : A ∈ g.marks) (mb : B ∈ g.marks)
    (eq : g.b A = g.b B) (a : g.full A l u) (b : g.full B l u)
    (va : m.visit A l ≤ u) (vb : m.visit B l ≤ u) : A = B := by
  by_cases ne : A ≠ B
  · have pa := geo.post A ma l a.1 u va a.2.2
    have pb := geo.post B mb l b.1 u vb b.2.2
    have sep := g.space m geo pr ma mb ne eq a.2.1 b.2.1 pa pb (by grind)
    have pos := OrderedRing.mul_pos pt (geo.positive A ma)
    grind
  · exact Classical.byContradiction ne
#print axioms packLine
#print axioms postUnique


/-- Lines 620–625. At most one visit is already past. Future visits
    lie in a length H*a window and are separated by at least θ*a/2.
    Even the weaker c ≥ 2 + 2H/θ suffices. -/
theorem multiplicity (geo : g.Geometry m θ r) (nd : g.marks.Nodup)
    (pr : 4*r ≤ θ) (pt : 0 < θ) (ph : 0 ≤ g.H) (pc : 0 ≤ c)
    (size : 2*θ + 2*g.H ≤ c*θ) : g.fullCount c := by
  intro l _ a u
  let P := fun A => g.b A = a ∧ g.full A l u
  let past := fun A => P A ∧ m.visit A l ≤ u
  let future := fun A => P A ∧ u < m.visit A l
  change tally g.marks P ≤ c
  by_cases ex : ∃ A ∈ g.marks, P A
  · obtain ⟨A,ma,ha⟩ := ex
    have pa : 0 < a := ha.1 ▸ geo.positive A ma
    have na : 0 ≤ a := by grind
    have dpos := OrderedRing.mul_pos pt pa
    have len := OrderedRing.mul_nonneg ph na
    have split : (tally g.marks P : R) = tally g.marks past + tally g.marks future := by
      unfold tally
      rw [← Cross.plus]
      apply totCong
      intro B _
      by_cases h : m.visit B l ≤ u
      · have no : ¬u < m.visit B l := by omega
        simp [past,future,h,no,takeIf]; grind
      · have yes : u < m.visit B l := by omega
        simp [past,future,h,yes,takeIf]; grind
    have first : (tally g.marks past : R) ≤ 1 := by
      unfold tally
      rw [uniqueSum _ nd past (by grind) (fun B mb C mc hb hc =>
        g.postUnique m geo pr pt mb mc (hb.1.1.trans hc.1.1.symm) hb.1.2 hc.1.2 hb.2 hc.2)]
      unfold takeIf; split <;> grind
    let x := fun B => 2*m.arc l (m.visit B l)
    have packed := packLine g.marks nd future x (2*m.arc l u)
      (2*m.arc l u + 2*g.H*a) (θ*a) (by grind) (by grind) (by
        intro B mb h
        obtain ⟨⟨eq,wl,bu,_⟩,uv⟩ := h
        have left := geo.mono l u (m.visit B l) (by omega)
        have right := geo.mono l (g.birth B) u bu
        have delay := (geo.delay B mb l wl).2.2
        unfold x; grind) (by
        intro B mb C mc hb hc ne ord
        obtain ⟨⟨eqb,wb,_,_⟩,_⟩ := hb
        obtain ⟨⟨eqc,wc,_,_⟩,_⟩ := hc
        obtain ⟨bv,vb,_⟩ := geo.delay B mb l wb
        obtain ⟨cv,vc,_⟩ := geo.delay C mc l wc
        have pb := geo.post B mb l wb _ (Nat.le_refl _) vb
        have pz := geo.post C mc l wc _ (Nat.le_refl _) vc
        unfold x at *
        have dist := g.space m geo pr mb mc ne (eqb.trans eqc.symm) bv cv pb pz (by grind)
        grind)
    have pastCost := OrderedRing.mul_le_mul_of_nonneg_right first
      (show 0 ≤ θ*a by grind)
    have cSize := OrderedRing.mul_le_mul_of_nonneg_right size na
    by_cases bad : c < tally g.marks P
    · have := OrderedRing.mul_lt_mul_of_pos_right bad dpos
      rw [split] at this
      grind
    · grind
  · unfold tally
    rw [Cross.zero _ (fun A ma => by
      have no : ¬ P A := fun p => ex ⟨A,ma,p⟩
      simp [takeIf,no])]
    exact pc

/-- Direct constructor of the atBirth field using one-dimensional
    assigned length and projection data, with no multiplicity input. -/
theorem atBirthOfMotion (geo : g.Geometry m θ r) (nd : g.marks.Nodup)
    (pr : 4*r ≤ θ) (pt : 0 < θ) (ph : 0 ≤ g.H) (pc : 0 ≤ c)
    (size : 2*θ + 2*g.H ≤ c*θ) (pq : 0 ≤ Q)
    (gap : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.b A < g.b B → 2*g.b A ≤ g.b B)
    (C : M) (mc : C ∈ g.marks) (pop : countR (g.ball C) ≤ T) :
    Layers Q T c (g.b C) ((g.initial Q).cutCost C) :=
  g.atBirth Q pq (fun A ma => by have := geo.positive A ma; grind) gap
    (g.multiplicity m geo nd pr pt ph pc size) C mc pop

#print axioms multiplicity
#print axioms atBirthOfMotion


/- Build canonical downstream indices so that Encoding and retain are
   consequences of the construction, including classes with no users. -/

private noncomputable def distinct (xs : List X) : List X := by
  classical
  exact xs.foldr (fun x ys => if x ∈ ys then ys else x::ys) []

private theorem distinctSpec (xs : List X) :
    (distinct xs).Nodup ∧ ∀ x, x ∈ distinct xs ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    have eq : distinct (x::xs) = if x ∈ distinct xs then distinct xs else x::distinct xs := rfl
    rw [eq]
    split
    next h =>
      have hx := (ih.2 x).mp h
      exact ⟨ih.1,fun y => by rw [ih.2,List.mem_cons]; grind⟩
    next h =>
      exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,fun y => by simp only [List.mem_cons,ih.2]⟩

private theorem nodupOfMap (xs : List X) (f : X → Row) (h : (xs.map f).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun m => fresh (List.mem_map.mpr ⟨x,m,rfl⟩),ih rest⟩

private theorem attachNodup (xs : List X) (nd : xs.Nodup) : xs.attach.Nodup := by
  apply nodupOfMap _ (fun x => x.val)
  simpa using (show (xs.attach.map (fun x => id x.val)).Nodup by
    rw [List.attach_map_val,List.map_id]; exact nd)

variable (U : R) (home : E → I) (i : I)

def keep (A : M) : Prop := 2*(g.initial Q).lost A ≤ U

noncomputable def survivors : List M := by
  classical
  exact g.marks.filter (fun A => decide (g.keep Q U A ∧ home (g.uses A) = i))

noncomputable def tag (A : M) := (g.uses A,g.ticket Q (g.uses A) (g.birth A))

noncomputable def keys : List (E × Option M) :=
  distinct ((g.survivors Q U home i).map (g.tag Q))

noncomputable def liveRows (A : M) := by
  classical
  exact (g.witnesses A).filter (fun l => decide (g.live Q A l))

abbrev MarkAt := {A // A ∈ g.survivors Q U home i}
abbrev KeyAt := {e // e ∈ g.keys Q U home i}
abbrev SegmentAt := (g.MarkAt Q U home i × Row) ⊕ g.KeyAt Q U home i

section OrderOnly
omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem memSurvivors {A : M} : A ∈ g.survivors Q U home i ↔
    A ∈ g.marks ∧ g.keep Q U A ∧ home (g.uses A) = i := by
  classical
  simp [survivors]

theorem memKeys {e : E × Option M} : e ∈ g.keys Q U home i ↔
    ∃ A ∈ g.survivors Q U home i, g.tag Q A = e := by
  rw [keys,(distinctSpec _).2,List.mem_map]

noncomputable def keyOf (A : g.MarkAt Q U home i) : g.KeyAt Q U home i :=
  ⟨_,(g.memKeys Q U home i).mpr ⟨A.val,A.property,rfl⟩⟩

noncomputable def users (e : g.KeyAt Q U home i) : List M := by
  classical
  exact (g.survivors Q U home i).filter (fun A => decide (g.tag Q A = e.val))

theorem memUsers {A : M} {e : g.KeyAt Q U home i} : A ∈ g.users Q U home i e ↔
    A ∈ g.survivors Q U home i ∧ g.tag Q A = e.val := by
  classical
  simp [users]

theorem nonemptyUsers (e : g.KeyAt Q U home i) : g.users Q U home i e ≠ [] := by
  obtain ⟨A,ma,h⟩ := (g.memKeys Q U home i).mp e.property
  have m := (g.memUsers Q U home i (e := e)).mpr ⟨ma,h⟩
  intro emp; rw [emp] at m; simp at m

noncomputable def lastUser (e : g.KeyAt Q U home i) : M :=
  (g.users Q U home i e).maxOn g.birth (g.nonemptyUsers Q U home i e)

theorem lastSpec (e : g.KeyAt Q U home i) :
    g.lastUser Q U home i e ∈ g.users Q U home i e ∧
      ∀ A ∈ g.users Q U home i e, g.birth A ≤ g.birth (g.lastUser Q U home i e) :=
  ⟨List.maxOn_mem,fun _ m => List.le_apply_maxOn_of_mem m⟩

end OrderOnly

/-- The terminal distances depend on the parent label only. W is
    H' in the text, and err is evaluated on the physical row at birth. -/
structure Distances (R M E Row : Type) where
  r : R
  W : R
  f : M → E → R
  err : Row → M → E → R

variable (d : Distances R M E Row)

def segRow : g.SegmentAt Q U home i → Row
  | .inl w => w.2
  | .inr e => g.owner e.val.1

noncomputable def plan :
    Transfer.Plan R (g.MarkAt Q U home i) (g.KeyAt Q U home i) (g.SegmentAt Q U home i) where
  labels := (g.keys Q U home i).attach
  birth A := g.birth A.val
  last e := g.birth (g.lastUser Q U home i e)
  b A := g.b A.val
  be e := g.be e.val.1
  bs := fun
    | .inl w => g.b w.1.val
    | .inr e => g.be e.val.1
  uses := g.keyOf Q U home i
  anchor := Sum.inr
  target A := d.r * g.b A.val
  width A := 3*d.W * g.b A.val
  lim A := 10*g.H * g.b A.val
  covers := fun
    | .inl w, C => g.live Q w.1.val w.2 ∧ g.full w.1.val w.2 (g.birth C.val)
    | .inr e, C => g.part Q (g.keep Q U) e.val.1 e.val.2 (g.birth C.val)
  f A e := d.f A.val e.val.1
  err w C e := d.err (g.segRow Q U home i w) C.val e.val.1

/-- Data for height and spatial refinements, independent of the cuts. -/
structure Refinement (R M Row : Type) where
  Atom : Type
  start : M → R
  cells : M → List (Height.Cell R)
  direct : M → Row → Height.Cell R → Prop
  atoms : List Atom
  size : Atom → R
  row : Atom → Row
  atCell : M → Atom → Height.Cell R
  present : M → Atom → Prop

variable (ref : I → Refinement R M Row)

noncomputable def slice : Height.Slice R where
  Mark := g.MarkAt Q U home i
  Label := g.KeyAt Q U home i
  Segment := g.SegmentAt Q U home i
  Row := Row
  Atom := (ref i).Atom
  plan := g.plan Q U home i d
  marks := (g.survivors Q U home i).attach
  rows A := g.liveRows Q A.val
  start A := (ref i).start A.val
  cells A := (ref i).cells A.val
  direct A := (ref i).direct A.val
  atoms := (ref i).atoms
  size := (ref i).size
  row := (ref i).row
  atCell A := (ref i).atCell A.val
  present A := (ref i).present A.val

noncomputable def links :
    (g.initial Q).Links (fun j => g.slice Q U home j d ref) where
  orig _ A := A.val
  parent _ e := e.val.1
  source _ e := e.val.2
  home := home


omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem encodingOfSlices (valid : ∀ A ∈ g.marks, g.uses A ∈ g.labels) :
    g.Encoding Q (g.links Q U home d ref) is := by
  constructor
  · intro j _
    exact attachNodup _ (distinctSpec _).1
  · intro j _ e _
    change g.KeyAt Q U home j at e
    obtain ⟨A,ma,eq⟩ := (g.memKeys Q U home j).mp e.property
    obtain ⟨mA,_,hj⟩ := (g.memSurvivors Q U home j).mp ma
    have eq' : g.uses A = e.val.1 := congrArg Prod.fst eq
    exact ⟨show e.val.1 ∈ g.labels from eq' ▸ valid A mA,rfl,
      show home e.val.1 = j from eq' ▸ hj⟩
  · intro j _ e _
    change g.KeyAt Q U home j at e
    obtain ⟨A,ma,eq⟩ := (g.memKeys Q U home j).mp e.property
    have eq' : g.uses A = e.val.1 := congrArg Prod.fst eq
    refine ⟨A,((g.memSurvivors Q U home j).mp ma).1,eq',?_⟩
    change g.ticket Q e.val.1 (g.birth A) = e.val.2
    rw [← eq']
    exact congrArg Prod.snd eq
  · intro j _ e _ f _ hp hs
    exact Subtype.ext (Prod.ext hp hs)

/-- Canonical output for Height.Initial.transfer. All witness accounting,
    all keys, the residue slices and their links are constructed here. -/
theorem canonicalCuts {L γ : R} (hp : Height.Params U r γ T c F Q)
    (geo : g.Geometry m θ r) (pr : 4*r ≤ θ) (pt : 0 < θ) (ph : 0 ≤ g.H)
    (size : 2*θ + 2*g.H ≤ c*θ) (nd : is.Nodup) (nr : g.rows.Nodup)
    (nm : g.marks.Nodup) (nl : g.labels.Nodup)
    (gap : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.b A < g.b B → 2*g.b A ≤ g.b B)
    (valid : ∀ A ∈ g.marks, g.uses A ∈ g.labels)
    (scale : ∀ A ∈ g.marks, g.be (g.uses A) = g.b A)
    (used : ∀ e ∈ g.labels, ∃ A ∈ g.marks, g.uses A = e)
    (classes : ∀ e ∈ g.labels, home e ∈ is)
    (pop : ∀ C ∈ g.marks, countR (g.ball C) ≤ T)
    (supp : g.overlap F)
    (exc : tot g.marks (fun A => g.b A * tally (g.witnesses A) (g.hidden A)) ≤ L) :
    (g.initial Q).Cuts (g.links Q U home d ref) is U L T c F Q := by
  apply g.assemble Q _ is hp (g.encodingOfSlices Q is U home d ref valid) nd nr nm nl
    (fun A ma => by have := geo.positive A ma; grind) gap _ pop
    (g.multiplicity m geo nm pr pt ph hp.mult size) supp exc
  · intro A ma keep
    let j := home (g.uses A)
    have mem : A ∈ g.survivors Q U home j := (g.memSurvivors Q U home j).mpr ⟨ma,keep,rfl⟩
    exact ⟨j,classes _ (valid A ma),⟨A,mem⟩,List.mem_attach _ _,rfl,rfl⟩
  · intro e me
    obtain ⟨A,ma,rfl⟩ := used e me
    exact ⟨A,ma,(scale A ma).symm⟩

#print axioms encodingOfSlices
#print axioms canonicalCuts


/-- Recount a single deletion either on inspected rows or on its
    mark's own witnesses. Both lists have distinct physical rows. -/
private theorem tallySame (xs ys : List X) (nx : xs.Nodup) (ny : ys.Nodup)
    (P : X → Prop) (both : ∀ x, P x → x ∈ xs ∧ x ∈ ys) :
    (tally xs P : R) = tally ys P := by
  have diag : ∀ (a b : List X), b.Nodup → (∀ x, P x → x ∈ b) →
      (tally a P : R) = tot a (fun x => tot b (fun y => takeIf (P x ∧ x = y) 1)) := by
    intro a b nb inc
    apply totCong
    intro x _
    rw [uniqueSum _ nb _ (by grind) (fun _ _ _ _ h h' => h.2.symm.trans h'.2)]
    have eq : (∃ y ∈ b, P x ∧ x = y) ↔ P x :=
      ⟨fun ⟨_,_,h,_⟩ => h,fun h => ⟨x,inc x h,h,rfl⟩⟩
    rw [propext eq]
  rw [diag xs ys ny (fun x h => (both x h).2),diag ys xs nx (fun x h => (both x h).1),
      Cross.swap xs ys]
  apply totCong
  intro y _
  apply totCong
  intro x _
  have eq : (P x ∧ x = y) ↔ (P y ∧ y = x) := by grind
  rw [propext eq]

private theorem filterCount (xs : List X) (p : X → Bool) :
    (countR (xs.filter p) : R) = tally xs (fun x => p x = true) := by
  unfold tally countR
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,Cross.cons]
    split
    next h => rw [Cross.cons,ih]; simp [takeIf,h]
    next h => rw [ih]; simp [takeIf,h]; grind

theorem lostExact (nr : g.rows.Nodup) (nm : g.marks.Nodup) (A : M)
    (nw : (g.witnesses A).Nodup) :
    (g.initial Q).lost A + countR (g.liveRows Q A) = countR (g.witnesses A) := by
  classical
  have move : tot g.marks (fun C => (g.initial Q).removed C A) =
      tot g.marks (fun C => tally (g.witnesses A) (g.charged Q C A)) := by
    apply totCong
    intro C _
    have nd : (g.ball C).Nodup := List.filter_sublist.nodup nr
    apply tallySame _ _ nd nw
    intro l h
    have hm := (g.causeSome Q h.2).2
    exact ⟨hm.1,hm.2.2.1⟩
  change tally (g.witnesses A) (g.hidden A) +
    tot g.marks (fun C => (g.initial Q).removed C A) + countR (g.liveRows Q A) =
    countR (g.witnesses A)
  rw [move]
  unfold liveRows
  rw [filterCount]
  unfold tally countR
  rw [Cross.swap g.marks (g.witnesses A),← Cross.plus,← Cross.plus]
  apply totCong
  intro l ml
  rw [uniqueSum _ nm _ (by grind) (fun _ _ _ _ h h' =>
    Option.some.inj (h.2.symm.trans h'.2))]
  by_cases h : g.hidden A l
  · simp [charged,live,takeIf,h]; grind
  · cases eq : g.cause Q A l with
    | none => simp [charged,live,takeIf,h,eq,ml]; grind
    | some C =>
      have mc := (g.causeSome Q eq).1
      simp [charged,live,takeIf,h,eq,ml,mc]; grind

theorem many (nr : g.rows.Nodup) (nm : g.marks.Nodup)
    (nw : ∀ A ∈ g.marks, (g.witnesses A).Nodup)
    (num : ∀ A ∈ g.marks, U ≤ countR (g.witnesses A))
    (A : g.MarkAt Q U home i) :
    U ≤ 2 * countR (g.liveRows Q A.val) := by
  obtain ⟨ma,keep,_⟩ := (g.memSurvivors Q U home i).mp A.property
  have h := g.lostExact Q nr nm A.val (nw A.val ma)
  have n := num A.val ma
  unfold Scene.keep at keep
  grind

#print axioms lostExact
#print axioms many


/-- Facts about the original (unsplit) objects. No deletion, cuts,
    split-support multiplicity, or candidate condition appears here. -/
structure LocalData : Prop where
  large : 1 < Q
  pos : ∀ A ∈ g.marks, 0 < g.b A
  one : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.birth A = g.birth B → g.b A = g.b B
  scale : ∀ A ∈ g.marks, g.be (g.uses A) = g.b A
  valid : ∀ A ∈ g.marks, g.uses A ∈ g.labels
  residue : ∀ A ∈ g.marks, ∀ B ∈ g.marks, home (g.uses A) = home (g.uses B) →
    g.b B < g.b A → Q*g.b B ≤ g.b A
  witnessRows : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, l ∈ g.rows
  supportRows : ∀ e ∈ g.labels, g.owner e ∈ g.rows
  triangle : ∀ A ∈ g.marks, ∀ l ∈ g.rows, ∀ e ∈ g.labels,
    g.dist A l ≤ d.err l A e + d.f A e
  anchor : ∀ e ∈ g.labels, ∀ C ∈ g.marks, g.support e (g.birth C) →
    d.err (g.owner e) C e ≤ g.H*g.be e
  width : g.H ≤ 3*d.W

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem markInfo (A : g.MarkAt Q U home i) :
    A.val ∈ g.marks ∧ g.keep Q U A.val ∧ home (g.uses A.val) = i :=
  (g.memSurvivors Q U home i).mp A.property

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem keyInfo (h : g.LocalData Q home d) (e : g.KeyAt Q U home i) :
    e.val.1 ∈ g.labels ∧ ∃ B ∈ g.marks,
      g.be e.val.1 = g.b B ∧ home (g.uses B) = i := by
  obtain ⟨B,mb,eq⟩ := (g.memKeys Q U home i).mp e.property
  obtain ⟨mB,_,hj⟩ := (g.memSurvivors Q U home i).mp mb
  have first : g.uses B = e.val.1 := congrArg Prod.fst eq
  rw [← first]
  exact ⟨h.valid B mB,B,mB,h.scale B mB,hj⟩

/-- The exact clean field of Transfer.Laws. Both kinds of surviving
    segments use the same birth-ball test on the original list. -/
theorem clean (h : g.LocalData Q home d)
    (A : g.MarkAt Q U home i) (w : g.SegmentAt Q U home i) (e : g.KeyAt Q U home i)
    (covers : (g.plan Q U home i d).covers w A)
    (small : (g.plan Q U home i d).bs w < (g.plan Q U home i d).b A)
    (near : (g.plan Q U home i d).err w A e + (g.plan Q U home i d).f A e ≤
      (g.plan Q U home i d).lim A) : False := by
  obtain ⟨ma,_,ia⟩ := g.markInfo Q U home i A
  have me := (g.keyInfo Q U home i d h e).1
  have ball (l : Row) (ml : l ∈ g.rows)
      (bound : d.err l A.val e.val.1 + d.f A.val e.val.1 ≤ 10*g.H*g.b A.val) :
      l ∈ g.ball A.val :=
    g.inBall.mpr ⟨ml, le_trans (h.triangle A.val ma l ml e.val.1 me) bound⟩
  cases w with
  | inl pair =>
    obtain ⟨B,l⟩ := pair
    obtain ⟨mb,_,ib⟩ := g.markInfo Q U home i B
    change g.live Q B.val l ∧ g.full B.val l (g.birth A.val) at covers
    have row := h.witnessRows B.val mb l covers.1.1
    have sm := h.residue A.val ma B.val mb (ia.trans ib.symm) small
    exact g.liveAvoid Q covers.1 ma (ball l row near) sm covers.2.2.1 covers.2.2.2
  | inr f =>
    obtain ⟨mf,B,mb,sz,ib⟩ := g.keyInfo Q U home i d h f
    change g.be f.val.1 < g.b A.val at small
    rw [sz] at small
    have sm := h.residue A.val ma B mb (ia.trans ib.symm) small
    rw [← sz] at sm
    exact g.partAvoid Q h.large h.pos h.scale h.one ma
      (ball _ (h.supportRows _ mf) near) sm
      (keep := g.keep Q U) (o := f.val.2) covers

theorem anchorFit (h : g.LocalData Q home d) (A C : g.MarkAt Q U home i)
    (lo : g.birth A.val ≤ g.birth C.val)
    (hi : g.birth C.val ≤ g.birth (g.lastUser Q U home i (g.keyOf Q U home i A))) :
    (g.plan Q U home i d).covers (.inr (g.keyOf Q U home i A)) C ∧
    d.err (g.owner (g.uses A.val)) C.val (g.uses A.val) ≤ 3*d.W*g.b A.val := by
  let e := g.keyOf Q U home i A
  let B := g.lastUser Q U home i e
  have mB : B ∈ g.users Q U home i e := (g.lastSpec Q U home i e).1
  obtain ⟨mb,tagEq⟩ := (g.memUsers Q U home i).mp mB
  obtain ⟨mb',kb,_⟩ := (g.memSurvivors Q U home i).mp mb
  obtain ⟨ma,ka,_⟩ := g.markInfo Q U home i A
  have first : g.uses B = g.uses A.val := congrArg Prod.fst tagEq
  have second : g.ticket Q (g.uses B) (g.birth B) = e.val.2 := congrArg Prod.snd tagEq
  rw [first] at second
  have part : g.part Q (g.keep Q U) (g.uses A.val) e.val.2 (g.birth C.val) :=
    ⟨A.val,ma,B,mb',⟨rfl,ka,rfl⟩,⟨first,kb,second⟩,lo,hi⟩
  have mc := (g.markInfo Q U home i C).1
  have err := h.anchor _ (h.valid _ ma) _ mc (g.partSub Q part)
  rw [h.scale _ ma] at err
  have pa := h.pos _ ma
  have w := OrderedRing.mul_le_mul_of_nonneg_right h.width (show 0 ≤ g.b A.val by grind)
  exact ⟨part,le_trans err w⟩

#print axioms clean
#print axioms anchorFit


/-- Numerical scale conditions and projection triangles before trimming.
    The row triangle is required even for unused segment indices since
    Transfer.Laws.segmentMetric is quantified over the entire type. -/
structure Projection (θ : R) : Prop where
  small : 2*d.r ≤ 1
  radius : 4*d.r ≤ θ
  rpos : 0 ≤ d.r
  wpos : 0 ≤ d.W
  gap : 200 ≤ Q
  fine : 200 ≤ d.r*Q
  margin : 0 ≤ 10*g.H - 2*d.r
  wide : 3*d.W + 500 ≤ (10*g.H - 2*d.r)*Q
  pair : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.birth A ≤ g.birth B →
    ∀ e ∈ g.labels, m.sep A B ≤ d.f A e + d.f B e
  endpoint : ∀ C ∈ g.marks, ∀ A ∈ g.marks, ∀ e ∈ g.labels, g.birth A ≤ g.birth C →
    d.f A (g.uses C) ≤ d.f A e + d.f C e + 66*g.b C ∧
    d.f A e ≤ d.f A (g.uses C) + d.f C e + 66*g.b C
  row : ∀ C ∈ g.marks, ∀ A ∈ g.marks, ∀ l, ∀ e ∈ g.labels, g.birth A ≤ g.birth C →
    d.err l A (g.uses C) ≤ d.err l A e + d.f C e + 66*g.b C

theorem laws (h : g.LocalData Q home d) (geo : g.Geometry m θ d.r)
    (proj : g.Projection Q m d θ) : Transfer.Laws (g.plan Q U home i d) := by
  have marks := fun A => (g.markInfo Q U home i A).1
  have labels := fun e => (g.keyInfo Q U home i d h e).1
  have room (A B : g.MarkAt Q U home i) (sm : g.b B.val < g.b A.val) :
      Q*g.b B.val ≤ g.b A.val :=
    h.residue _ (marks A) _ (marks B) ((g.markInfo Q U home i A).2.2.trans
      (g.markInfo Q U home i B).2.2.symm) sm
  have nonneg (A : g.MarkAt Q U home i) : 0 ≤ g.b A.val := by
    have := h.pos _ (marks A); grind
  refine ⟨fun _ => List.mem_attach _ _, fun A => h.pos _ (marks A), ?_, ?_, ?_, ?_, ?_,
    ?_, g.clean Q U home i d h, ?_, fun A => h.scale _ (marks A),
    g.anchorFit Q U home i d h, ?_, ?_⟩
  · intro A
    change 2*(d.r*g.b A.val) ≤ g.b A.val
    have := OrderedRing.mul_le_mul_of_nonneg_right proj.small (nonneg A)
    grind
  · intro A e sm
    change g.be e.val.1 < g.b A.val at sm
    change 200*g.be e.val.1 ≤ g.b A.val
    obtain ⟨_,B,mb,eq,j⟩ := g.keyInfo Q U home i d h e
    rw [eq] at sm ⊢
    have pb := h.pos B mb
    have s := OrderedRing.mul_le_mul_of_nonneg_right proj.gap (show 0 ≤ g.b B by grind)
    exact le_trans s (h.residue _ (marks A) B mb ((g.markInfo Q U home i A).2.2.trans j.symm) sm)
  · intro A B sm
    change 200*g.b B.val ≤ d.r*g.b A.val
    have low := OrderedRing.mul_le_mul_of_nonneg_right proj.fine (nonneg B)
    have high := OrderedRing.mul_le_mul_of_nonneg_left (room A B sm) proj.rpos
    grind
  · intro A B sm
    change g.b B.val < g.b A.val at sm
    have := proj.wpos
    exact OrderedRing.mul_le_mul_of_nonneg_left (show g.b B.val ≤ g.b A.val by grind)
      (show 0 ≤ 3*d.W by grind)
  · intro A B sm
    change 3*d.W*g.b B.val + 500*g.b B.val + 2*(d.r*g.b A.val) ≤ 10*g.H*g.b A.val
    have low := OrderedRing.mul_le_mul_of_nonneg_right proj.wide (nonneg B)
    have high := OrderedRing.mul_le_mul_of_nonneg_left (room A B sm) proj.margin
    grind
  · intro A B e eq left right
    change g.b A.val = g.b B.val at eq
    change d.f A.val e.val.1 ≤ 2*(d.r*g.b A.val) at left
    change d.f B.val e.val.1 ≤ 2*(d.r*g.b B.val) at right
    have bound := OrderedRing.mul_le_mul_of_nonneg_right proj.radius (nonneg A)
    apply Subtype.ext
    by_cases ne : A.val ≠ B.val
    · by_cases ord : g.birth A.val ≤ g.birth B.val
      · have far := geo.apart _ (marks A) _ (marks B) ne eq ord
        have close := proj.pair _ (marks A) _ (marks B) ord _ (labels e)
        grind
      · have rev : g.birth B.val ≤ g.birth A.val := by omega
        have far := geo.apart _ (marks B) _ (marks A) (Ne.symm ne) eq.symm rev
        have close := proj.pair _ (marks B) _ (marks A) rev _ (labels e)
        grind
    · exact Classical.byContradiction ne
  · intro A
    refine ⟨(g.lastSpec Q U home i (g.keyOf Q U home i A)).2 A.val ?_,h.scale _ (marks A)⟩
    exact (g.memUsers Q U home i).mpr ⟨A.property,rfl⟩
  · exact fun C A e => proj.endpoint _ (marks C) _ (marks A) _ (labels e)
  · exact fun C A w e => proj.row _ (marks C) _ (marks A) (g.segRow Q U home i w) _ (labels e)

#print axioms laws


/-- Directed row distance and the three projection comparisons needed
    at a nondirect first hit. All comparisons use the original marks. -/
structure PathData (δ : Row → Nat → Nat → R) : Prop where
  radius : d.r ≤ 9*g.H
  ball : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A,
    g.dist A l ≤ m.err A l (m.visit A l) + (m.arc l (m.visit A l) - m.arc l (g.birth A))
  terminal : ∀ B ∈ g.marks, d.f B (g.uses B) ≤ 66*g.b B
  hidden : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, ∀ v u,
    g.birth A ≤ v → v ≤ u → u ≤ g.finish A l → d.W*g.b A < δ l v u → g.hidden A l
  compare : ∀ A ∈ g.marks, ∀ B ∈ g.marks, ∀ l ∈ g.rows, ∀ u,
    g.birth A ≤ g.birth B → g.birth B ≤ u →
    d.f A (g.uses B) ≤ m.err A l u + (m.err B l u + d.f B (g.uses B)) ∧
    m.err A l u ≤ d.f A (g.uses B) + (m.err B l u + d.f B (g.uses B))
  project : ∀ V ∈ g.marks, ∀ B ∈ g.marks, ∀ l ∈ g.rows, ∀ u,
    g.birth V ≤ g.birth B → g.birth B ≤ u →
    d.err l V (g.uses B) ≤ δ l (g.birth V) u + m.err B l u + d.f B (g.uses B)

/-- Lines 691–709, from a smaller live segment at the actual sample.
    This discharges FirstHits.overlap given a local first-hit witness. -/
theorem overlapFromVisit {δ : Row → Nat → Nat → R} (h : g.LocalData Q home d)
    (geo : g.Geometry m θ d.r) (proj : g.Projection Q m d θ)
    (path : g.PathData m d δ) (A B : g.MarkAt Q U home i) (l : Row) (u : Nat)
    (small : g.b B.val < g.b A.val)
    (liveA : g.live Q A.val l) (liveB : g.live Q B.val l)
    (a : g.full A.val l u) (b : g.full B.val l u) (post : m.visit B.val l ≤ u) :
    OverlapAt (g.plan Q U home i d) A (m.err A.val l u) := by
  obtain ⟨ma,_,ia⟩ := g.markInfo Q U home i A
  obtain ⟨mb,_,ib⟩ := g.markInfo Q U home i B
  have row := h.witnessRows _ ma l liveA.1
  have pa : 0 ≤ g.b A.val := by have := h.pos _ ma; grind
  have pb : 0 ≤ g.b B.val := by have := h.pos _ mb; grind
  have near : g.dist A.val l ≤ 10*g.H*g.b A.val := by
    have first := path.ball _ ma l liveA.1
    obtain ⟨_,endv,delay⟩ := geo.delay _ ma l liveA.1
    have atv := geo.post _ ma l liveA.1 _ (Nat.le_refl _) endv
    have rad := OrderedRing.mul_le_mul_of_nonneg_right path.radius pa
    grind
  have sm := h.residue _ ma _ mb (ia.trans ib.symm) small
  have before := g.earlier Q ma liveB a.2.1 b.2.2 sm row near
  have ab : g.birth A.val ≤ g.birth B.val := by omega
  have cmp := path.compare _ ma _ mb l row u ab b.2.1
  have good := geo.post _ mb l b.1 u post b.2.2
  have used := path.terminal B.val mb
  have rad := OrderedRing.mul_le_mul_of_nonneg_right proj.small pb
  have close : m.err B.val l u + d.f B.val (g.uses B.val) ≤ 67*g.b B.val := by grind
  refine ⟨B,small,ab,?_,?_,?_⟩
  · change d.f A.val (g.uses B.val) ≤ m.err A.val l u + 67*g.b B.val
    grind
  · change m.err A.val l u ≤ d.f A.val (g.uses B.val) + 67*g.b B.val
    grind
  · intro V av vb
    change g.birth A.val ≤ g.birth V.val at av
    change g.birth V.val ≤ g.birth B.val at vb
    have vu := Nat.le_trans vb b.2.1
    have ve := Nat.le_trans vu a.2.2
    have bounded : δ l (g.birth V.val) u ≤ d.W*g.b A.val := by
      by_cases bad : d.W*g.b A.val < δ l (g.birth V.val) u
      · exact False.elim (liveA.2.1 (path.hidden _ ma l liveA.1 _ _ av vu a.2.2 bad))
      · grind
    have comp := path.project _ (g.markInfo Q U home i V).1 _ mb l row u vb b.2.1
    have wp := OrderedRing.mul_nonneg proj.wpos pa
    refine ⟨Sum.inl (A,l),⟨liveA,liveA.1,av,ve⟩,le_refl _,?_⟩
    change d.err l V.val (g.uses B.val) ≤ 3*d.W*g.b A.val + 67*g.b B.val
    grind

#print axioms overlapFromVisit

/-- Remaining first-hit inputs. Presence at a common spatial atom is
    witnessed by a common time on its row. In particular, separation of
    equal scales and surviving row counts are not assumed here. -/
structure FirstHits (L : R) : Prop where
  atoms : (ref i).atoms.Nodup
  nonneg : ∀ x ∈ (ref i).atoms, 0 ≤ (ref i).size x
  length : tot (ref i).atoms (ref i).size ≤ L
  time : ∀ x ∈ (ref i).atoms, ∃ u, ∀ A : g.MarkAt Q U home i,
    (ref i).present A.val x →
    g.full A.val ((ref i).row x) u ∧ m.visit A.val ((ref i).row x) ≤ u
  start : ∀ A : g.MarkAt Q U home i, 4*(ref i).start A.val = d.r*g.b A.val
  chain : ∀ A : g.MarkAt Q U home i, Chain ((ref i).start A.val) (d.r*g.b A.val)
    ((ref i).cells A.val)
  refined : ∀ A : g.MarkAt Q U home i, Refined (g.plan Q U home i d) A ((ref i).cells A.val)
  path : ∀ A : g.MarkAt Q U home i, ∀ l ∈ g.liveRows Q A.val, ∀ cell ∈ (ref i).cells A.val,
    (ref i).direct A.val l cell → ∃ xs, xs.Sublist (ref i).atoms ∧
      (g.slice Q U home i d ref).Run A l cell cell.lo cell.hi xs
  overlap : ∀ A : g.MarkAt Q U home i, ∀ l ∈ g.liveRows Q A.val, ∀ cell ∈ (ref i).cells A.val,
    ¬(ref i).direct A.val l cell →
      ∃ (B : g.MarkAt Q U home i) (u : Nat), g.b B.val < g.b A.val ∧ g.live Q B.val l ∧
        g.full A.val l u ∧ g.full B.val l u ∧ m.visit B.val l ≤ u ∧ m.err A.val l u = cell.y

variable {L γ : R}

theorem validSlice {δ : Row → Nat → Nat → R} (path : g.PathData m d δ)
    (h : g.LocalData Q home d) (geo : g.Geometry m θ d.r)
    (proj : g.Projection Q m d θ) (pt : 0 < θ)
    (nr : g.rows.Nodup) (nm : g.marks.Nodup)
    (nw : ∀ A ∈ g.marks, (g.witnesses A).Nodup)
    (num : ∀ A ∈ g.marks, U ≤ countR (g.witnesses A))
    (hits : g.FirstHits Q m U home i d ref L) :
    (g.slice Q U home i d ref).Valid U d.r L := by
  have ns : (g.survivors Q U home i).Nodup := List.filter_sublist.nodup nm
  refine ⟨g.laws Q m U home i d h geo proj,attachNodup _ ns,
    attachNodup _ (distinctSpec _).1,?_,hits.atoms,hits.nonneg,hits.length,?_,?_,
    fun A _ => g.many Q U home i nr nm nw num A,fun _ _ => rfl,fun A _ => hits.start A,
    fun A _ => hits.chain A,fun A _ => hits.refined A,
    fun A _ => hits.path A,?_⟩
  · intro A _
    change g.MarkAt Q U home i at A
    exact List.filter_sublist.nodup (nw _ (g.markInfo Q U home i A).1)
  · intro x mx A B ha hb eq
    obtain ⟨u,loc⟩ := hits.time x mx
    obtain ⟨fa,va⟩ := loc A ha
    obtain ⟨fb,vb⟩ := loc B hb
    exact Subtype.ext (g.postUnique m geo proj.radius pt (g.markInfo Q U home i A).1
      (g.markInfo Q U home i B).1 eq fa fb va vb)
  · intro e _
    change g.KeyAt Q U home i at e
    obtain ⟨_,B,mb,eq,_⟩ := g.keyInfo Q U home i d h e
    change 0 ≤ g.be e.val.1
    rw [eq]; have := h.pos _ mb; grind
  · intro A _ l ml cell mc notDirect
    change g.MarkAt Q U home i at A
    change l ∈ g.liveRows Q A.val at ml
    obtain ⟨B,u,sm,lb,fa,fb,post,y⟩ := hits.overlap A l ml cell mc notDirect
    have la : g.live Q A.val l := by
      classical
      unfold liveRows at ml
      have yes := (List.mem_filter.mp ml).2
      exact of_decide_eq_true yes
    rw [← y]
    exact g.overlapFromVisit Q m U home i d h geo proj path A B l u sm la lb fa fb post

/-- End-to-end connection to the existing denominator-cleared theorem.
    There is no Initial, Cuts, Links, Layers, Laws, Valid, multiplicity or
    survival certificate among the hypotheses. -/
theorem transfer {δ : Row → Nat → Nat → R} (hp : Height.Params U d.r γ T c F Q)
    (path : g.PathData m d δ)
    (h : g.LocalData Q home d) (geo : g.Geometry m θ d.r) (proj : g.Projection Q m d θ)
    (pt : 0 < θ) (ph : 0 ≤ g.H) (size : 2*θ + 2*g.H ≤ c*θ)
    (nd : is.Nodup) (nr : g.rows.Nodup) (nm : g.marks.Nodup) (nl : g.labels.Nodup)
    (nw : ∀ A ∈ g.marks, (g.witnesses A).Nodup)
    (num : ∀ A ∈ g.marks, U ≤ countR (g.witnesses A))
    (gap : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.b A < g.b B → 2*g.b A ≤ g.b B)
    (used : ∀ e ∈ g.labels, ∃ A ∈ g.marks, g.uses A = e)
    (classes : ∀ e ∈ g.labels, home e ∈ is)
    (pop : ∀ C ∈ g.marks, countR (g.ball C) ≤ T)
    (supp : g.overlap F)
    (exc : tot g.marks (fun A => g.b A * tally (g.witnesses A) (g.hidden A)) ≤ L)
    (pl : 0 ≤ L) (bound : countR is ≤ 512*γ)
    (hits : ∀ j ∈ is, g.FirstHits Q m U home j d ref L) :
    U * tot g.marks g.b ≤ 2^92 * (γ*L + U*tot g.labels g.be) := by
  have cuts := g.canonicalCuts Q is m U home d ref hp geo proj.radius pt ph size nd nr nm nl
    gap h.valid h.scale used classes pop supp exc
  exact (g.initial Q).transferCleared (g.links Q U home d ref) hp cuts
    (fun j mj => g.validSlice Q m U home j d ref path h geo proj pt nr nm nw num (hits j mj))
    pl bound

#print axioms validSlice
#print axioms transfer


end Scene
end CutGeom

