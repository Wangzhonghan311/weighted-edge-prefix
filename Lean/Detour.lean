/- Lemma 6. Recursively split the enclosing time interval into five
   pieces. The available potential is assigned length minus directed
   endpoint distance. Interior multiplicity is charged without coloring. -/
import CutGeom

open Lean.Grind Std Cross Height CutGeom
set_option maxHeartbeats 1400000
namespace Detour
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {X M E Row : Type} {a c : R}

structure Family (R X τ : Type) where
  xs : List X
  b : X → R
  left : X → τ
  right : X → τ
  bad : X → Prop
  dist : τ → τ → R
  arc : τ → R

namespace Family
variable {τ : Type} [LE τ] [LT τ] [IsLinearOrder τ] [LawfulOrderLT τ]
variable (f : Family R X τ)

def inside (l r : τ) (x : X) : Prop := f.bad x ∧ l ≤ f.left x ∧ f.right x ≤ r
def crosses (x : X) (v : τ) : Prop := f.left x < v ∧ v < f.right x
noncomputable def mass (l r : τ) :=
  tot f.xs (fun x => takeIf (f.inside l r x) (f.b x))
def slack (l r : τ) := f.arc r - f.arc l - f.dist l r

structure Conditions (a c : R) : Prop where
  pa : 0 < a
  pc : 0 ≤ c
  pos : ∀ x ∈ f.xs, 0 < f.b x
  gap : ∀ x ∈ f.xs, ∀ y ∈ f.xs, f.b x < f.b y → 2*f.b x ≤ f.b y
  mult : ∀ b v, tally f.xs (fun x => f.b x = b ∧ f.bad x ∧ f.crosses x v) ≤ c
  nonneg : ∀ l r, l ≤ r → 0 ≤ f.dist l r
  length : ∀ l r, l ≤ r → f.dist l r ≤ f.arc r - f.arc l
  triangle : ∀ l u r, l ≤ u → u ≤ r → f.dist l r ≤ f.dist l u + f.dist u r
  gain : ∀ x ∈ f.xs, f.bad x → ∃ u v, f.left x ≤ u ∧ u ≤ v ∧ v ≤ f.right x ∧
    f.dist (f.left x) (f.right x) + a*f.b x < f.dist u v

/-- One inserted time only charges strict interior crossings. -/
theorem split (h : f.Conditions a c) (l p r : τ) {b : R} (pb : 0 ≤ b)
    (maximal : ∀ x ∈ f.xs, f.inside l r x → f.b x ≤ b) :
    f.mass l r ≤ f.mass l p + f.mass p r + 2*c*b := by
  let hit := fun x v => f.inside l r x ∧ f.crosses x v
  have one : (0:R) ≤ 1 := by grind
  have layer := CutGeom.layers f.xs f.b hit [p] (Q := (1:R)) (T := 1) (cap := c)
    one pb (by unfold countR; rw [Cross.cons,Cross.nil]; grind)
    (fun x m => by have := h.pos x m; grind) h.gap
    (fun x m _ _ hx => by have := maximal x m hx.1; grind)
    (fun v _ z => le_trans (tallyMono (fun _ _ hx =>
      ⟨hx.1,hx.2.1.1,hx.2.2⟩)) (h.mult z v))
  have charge := Height.Initial.series one one h.pc layer
  have bound : f.mass l r ≤ f.mass l p + f.mass p r +
      tot f.xs (fun x => f.b x * tally [p] (hit x)) := by
    unfold mass
    rw [← Cross.plus,← Cross.plus]
    apply Cross.mono
    intro x mx
    have px := h.pos x mx
    have nn := posTake (P := f.inside l p x) (show 0 ≤ f.b x by grind)
    have nn' := posTake (P := f.inside p r x) (show 0 ≤ f.b x by grind)
    have np := OrderedRing.mul_nonneg (show 0 ≤ f.b x by grind)
      (tallyPos [p] (hit x) (R := R))
    by_cases ins : f.inside l r x
    · rw [show takeIf (f.inside l r x) (f.b x) = f.b x by simp [takeIf,ins]]
      by_cases left : f.right x ≤ p
      · have fit : f.inside l p x := ⟨ins.1,ins.2.1,left⟩
        rw [show takeIf (f.inside l p x) (f.b x) = f.b x by simp [takeIf,fit]]
        grind
      by_cases right : p ≤ f.left x
      · have fit : f.inside p r x := ⟨ins.1,right,ins.2.2⟩
        rw [show takeIf (f.inside p r x) (f.b x) = f.b x by simp [takeIf,fit]]
        grind
      have yes : hit x p := ⟨ins,by unfold crosses; grind⟩
      rw [show (tally [p] (hit x) : R) = 1 by simp [tally,takeIf,yes]; grind]
      grind
    · rw [show takeIf (f.inside l r x) (f.b x) = 0 by simp [takeIf,ins]]
      grind
  grind

#print axioms split


/-- Induction on the number of offending intervals still enclosed.
    This works also for real times and requires no mesh approximation. -/
theorem excursion (h : f.Conditions a c) (l r : τ) (lr : l ≤ r) :
    a*f.mass l r ≤ 8*c*f.slack l r := by
  classical
  let active := fun p q => f.xs.filter (fun x => decide (f.inside p q x))
  suffices aux : ∀ n : Nat, ∀ l r : τ, l ≤ r → (active l r).length ≤ n →
      a*f.mass l r ≤ 8*c*f.slack l r from aux _ l r lr (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro left right le size
    have pc := h.pc
    by_cases ne : ∃ x ∈ f.xs, f.inside left right x
    · obtain ⟨x,mx,⟨bad,low,high⟩,maximal⟩ :=
        Transfer.maxOnList f.b (f.inside left right) f.xs ne
      obtain ⟨u,v,su,uv,vt,jump⟩ := h.gain x mx bad
      have pa := h.pa
      have pb := h.pos x mx
      have positive := OrderedRing.mul_pos pa pb
      have st : f.left x ≤ f.right x := by grind
      have base := h.nonneg _ _ st
      have strict : u < v := by
        by_cases eq : u = v
        · subst v
          have len := h.length u u (le_refl _)
          grind
        · grind
      have inner : f.left x < u ∨ v < f.right x := by
        by_cases eq : f.left x = u ∧ v = f.right x
        · rw [← eq.1,eq.2] at jump
          grind
        · grind
      have recBound (p q : τ) (ord : p ≤ q) (lp : left ≤ p) (qr : q ≤ right)
          (skip : ¬ (p ≤ f.left x ∧ f.right x ≤ q)) :
          a*f.mass p q ≤ 8*c*f.slack p q := by
        have eq : active p q = (active left right).filter (fun y => decide (f.inside p q y)) := by
          unfold active
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          by_cases fit : f.inside p q y
          · have old : f.inside left right y :=
              ⟨fit.1,le_trans lp fit.2.1,le_trans fit.2.2 qr⟩
            simp [fit,old]
          · simp [fit]
        have less : (active p q).length < (active left right).length := by
          rw [eq]
          apply List.length_filter_lt_length_iff_exists.mpr
          refine ⟨x,List.mem_filter.mpr ⟨mx,decide_eq_true ⟨bad,low,high⟩⟩,?_⟩
          simp [inside,skip]
        exact ih _ (Nat.lt_of_lt_of_le less size) p q ord (Nat.le_refl _)
      have c₁ := recBound _ _ low (le_refl _) (by grind) (by grind)
      have c₂ := recBound _ _ su low (by grind) (by grind)
      have c₃ := recBound _ _ uv (by grind) (by grind) (by grind)
      have c₄ := recBound _ _ vt (by grind) high (by grind)
      have c₅ := recBound _ _ high (by grind) (le_refl _) (by grind)
      have cut (p q : τ) (lp : left ≤ p) :
          f.mass p right ≤ f.mass p q + f.mass q right + 2*c*f.b x :=
        f.split h p q right (by grind) (fun y my inside =>
          maximal y my ⟨inside.1,le_trans lp inside.2.1,inside.2.2⟩)
      have t₁ := cut left (f.left x) (le_refl _)
      have t₂ := cut (f.left x) u low
      have t₃ := cut u v (by grind)
      have t₄ := cut v (f.right x) (by grind)
      have removed : f.mass left right ≤
          f.mass left (f.left x) + f.mass (f.left x) u + f.mass u v +
          f.mass v (f.right x) + f.mass (f.right x) right + 8*c*f.b x := by grind
      have release : f.slack left (f.left x) + f.slack (f.left x) u + f.slack u v +
          f.slack v (f.right x) + f.slack (f.right x) right + a*f.b x ≤
          f.slack left right := by
        have t := h.triangle left (f.left x) right low (by grind)
        have t' := h.triangle (f.left x) (f.right x) right st high
        have z := h.nonneg _ _ su
        have z' := h.nonneg _ _ vt
        unfold slack
        grind
      have debit := OrderedRing.mul_le_mul_of_nonneg_left removed (show 0 ≤ a by grind)
      have credit := OrderedRing.mul_le_mul_of_nonneg_left release (show 0 ≤ 8*c by grind)
      grind
    · have pos : 0 ≤ f.slack left right := by
        have := h.length left right le
        unfold slack
        grind
      have cap := OrderedRing.mul_nonneg pc pos
      unfold mass
      rw [Cross.zero _ (fun x mx => by
        have no : ¬ f.inside left right x := fun p => ne ⟨x,mx,p⟩
        simp [takeIf,no])]
      grind

theorem row (f : Family R X Nat) (h : f.Conditions a c) (N : Nat)
    (endpoints : ∀ x ∈ f.xs, f.bad x → f.right x ≤ N) :
    a*tot f.xs (fun x => takeIf (f.bad x) (f.b x)) ≤ 8*c*(f.arc N - f.arc 0) := by
  have eq : tot f.xs (fun x => takeIf (f.bad x) (f.b x)) = f.mass 0 N := by
    apply totCong
    intro x mx
    have iff : f.inside 0 N x ↔ f.bad x :=
      ⟨fun p => p.1, fun p => ⟨p,Nat.zero_le _,endpoints x mx p⟩⟩
    rw [propext iff]
  rw [eq]
  have cost := f.excursion h 0 N (Nat.zero_le _)
  unfold slack at cost
  have pos := OrderedRing.mul_nonneg h.pc (h.nonneg 0 N (Nat.zero_le _))
  grind

/-- Least-upper-bound characterization of the directed diameter.
    In particular the diameter need not be attained. -/
def Diameter (D : X → R) : Prop :=
  ∀ x ∈ f.xs, ∀ z : R, D x ≤ z ↔ ∀ u v,
    f.left x ≤ u → u ≤ v → v ≤ f.right x → f.dist u v ≤ z

def exceeds (D : X → R) (a : R) (x : X) : Prop :=
  a*f.b x < D x - f.dist (f.left x) (f.right x)

/-- The paper's disjoint-interior case on an arbitrary linearly ordered
    time axis. We obtain 8 instead of 16 in the cleared inequality. -/
theorem lemmaSix (D : X → R) (diam : f.Diameter D)
    (l r : τ) (lr : l ≤ r) (pa : 0 < a) (nd : f.xs.Nodup)
    (pos : ∀ x ∈ f.xs, 0 < f.b x)
    (gap : ∀ x ∈ f.xs, ∀ y ∈ f.xs, f.b x < f.b y → 2*f.b x ≤ f.b y)
    (bounds : ∀ x ∈ f.xs, l ≤ f.left x ∧ f.left x ≤ f.right x ∧ f.right x ≤ r)
    (disjoint : ∀ x ∈ f.xs, ∀ y ∈ f.xs, ∀ v, f.b x = f.b y →
      f.crosses x v → f.crosses y v → x = y)
    (nonneg : ∀ u v, u ≤ v → 0 ≤ f.dist u v)
    (length : ∀ u v, u ≤ v → f.dist u v ≤ f.arc v - f.arc u)
    (triangle : ∀ u v w, u ≤ v → v ≤ w → f.dist u w ≤ f.dist u v + f.dist v w) :
    a*tot f.xs (fun x => takeIf (f.exceeds D a x) (f.b x)) ≤ 8*(f.arc r - f.arc l) := by
  let k : Family R X τ := { f with bad := f.exceeds D a }
  have h : k.Conditions a 1 := by
    refine ⟨pa,by grind,pos,gap,?_,nonneg,length,triangle,?_⟩
    · intro b v
      let P := fun x => f.b x = b ∧ f.exceeds D a x ∧ f.crosses x v
      change (tally f.xs P : R) ≤ 1
      unfold tally
      rw [CutGeom.Scene.uniqueSum _ nd P (by grind) (fun x mx y my hx hy =>
        disjoint x mx y my v (hx.1.trans hy.1.symm) hx.2.2 hy.2.2)]
      unfold takeIf; split <;> grind
    · intro x mx bad
      change a*f.b x < D x - f.dist (f.left x) (f.right x) at bad
      apply Classical.byContradiction
      intro fail
      have le : D x ≤ f.dist (f.left x) (f.right x) + a*f.b x := by
        apply (diam x mx _).mpr
        intro u v su uv vt
        by_cases yes : f.dist (f.left x) (f.right x) + a*f.b x < f.dist u v
        · exact False.elim (fail ⟨u,v,su,uv,vt,yes⟩)
        · grind
      grind
  have eq : tot f.xs (fun x => takeIf (f.exceeds D a x) (f.b x)) = k.mass l r := by
    apply totCong
    intro x mx
    have iff : k.inside l r x ↔ f.exceeds D a x :=
      ⟨fun p => p.1, fun p => ⟨p,(bounds x mx).1,(bounds x mx).2.2⟩⟩
    rw [propext iff]
  rw [eq]
  have cap := k.excursion h l r lr
  change a*k.mass l r ≤ 8*1*(f.arc r - f.arc l - f.dist l r) at cap
  have := nonneg l r lr
  grind

/-- Per-row data for summing the disjoint-interior estimate. -/
structure RowData (D : X → R) (l r : τ) : Prop where
  diameter : f.Diameter D
  order : l ≤ r
  once : f.xs.Nodup
  positive : ∀ x ∈ f.xs, 0 < f.b x
  gap : ∀ x ∈ f.xs, ∀ y ∈ f.xs, f.b x < f.b y → 2*f.b x ≤ f.b y
  bounds : ∀ x ∈ f.xs, l ≤ f.left x ∧ f.left x ≤ f.right x ∧ f.right x ≤ r
  disjoint : ∀ x ∈ f.xs, ∀ y ∈ f.xs, ∀ v, f.b x = f.b y →
    f.crosses x v → f.crosses y v → x = y
  nonneg : ∀ u v, u ≤ v → 0 ≤ f.dist u v
  length : ∀ u v, u ≤ v → f.dist u v ≤ f.arc v - f.arc u
  triangle : ∀ u v w, u ≤ v → v ≤ w → f.dist u w ≤ f.dist u v + f.dist v w

theorem lemmaSixRows (rows : List Row) (data : Row → Family R X τ)
    (D : Row → X → R) (l r : Row → τ) (pa : 0 < a)
    (valid : ∀ i ∈ rows, (data i).RowData (D i) (l i) (r i)) :
    a*tot rows (fun i => tot (data i).xs
      (fun x => takeIf ((data i).exceeds (D i) a x) ((data i).b x))) ≤
      8*tot rows (fun i => (data i).arc (r i) - (data i).arc (l i)) := by
  rw [← Cross.times,← Cross.times]
  apply Cross.mono
  intro i mi
  have h := valid i mi
  exact (data i).lemmaSix (D i) h.diameter (l i) (r i) h.order pa h.once h.positive
    h.gap h.bounds h.disjoint h.nonneg h.length h.triangle

#print axioms lemmaSixRows
#print axioms lemmaSix
#print axioms excursion
#print axioms row
end Family


namespace Hidden
open CutGeom.Scene
variable (g : Scene R M E Row) (m : Motion R M Row) (δ : Row → Nat → Nat → R)
variable {θ r W L : R}

def onRow (l : Row) : Family R M Nat where
  xs := g.marks
  b := g.b
  left := g.birth
  right A := g.finish A l
  bad A := l ∈ g.witnesses A ∧ g.hidden A l
  dist := δ l
  arc := m.arc l

/-- Only individual directed distances and the actual deletion test.
    Times may include the two interior witnesses to every strict
    supremum inequality, in addition to the original finite events. -/
structure Directed (W : R) : Prop where
  nonneg : ∀ l ∈ g.rows, ∀ u v, u ≤ v → 0 ≤ δ l u v
  length : ∀ l ∈ g.rows, ∀ u v, u ≤ v → δ l u v ≤ m.arc l v - m.arc l u
  triangle : ∀ l ∈ g.rows, ∀ u v w, u ≤ v → v ≤ w → δ l u w ≤ δ l u v + δ l v w
  via : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, ∀ u v, g.birth A ≤ u → u ≤ v →
    δ l (g.birth A) v ≤ δ l (g.birth A) u + m.err A l u + m.err A l v
  detects : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, g.hidden A l →
    ∃ u v, g.birth A ≤ u ∧ u ≤ v ∧ v ≤ g.finish A l ∧ W*g.b A < δ l u v

theorem endpoint (geo : g.Geometry m θ r) (dir : Directed g m δ W)
    {l : Row} (ml : l ∈ g.rows) {A : M} (ma : A ∈ g.marks) (wa : l ∈ g.witnesses A) :
    δ l (g.birth A) (g.finish A l) ≤ (g.H + 2*r)*g.b A := by
  obtain ⟨sv,ve,short⟩ := geo.delay A ma l wa
  have arrival := geo.post A ma l wa _ (Nat.le_refl _) ve
  have depart := geo.post A ma l wa _ ve (Nat.le_refl _)
  have via := dir.via A ma l wa _ _ sv ve
  have bound := dir.length l ml _ _ sv
  grind

theorem conditions (geo : g.Geometry m θ r) (dir : Directed g m δ W)
    (pa : 0 < W-g.H-2*r) (pc : 0 ≤ c) (mult : g.fullCount c)
    (gap : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.b A < g.b B → 2*g.b A ≤ g.b B)
    {l : Row} (ml : l ∈ g.rows) :
    (onRow g m δ l).Conditions (W-g.H-2*r) c := by
  refine ⟨pa,pc,geo.positive,gap,?_,dir.nonneg _ ml,dir.length _ ml,dir.triangle _ ml,?_⟩
  · intro b v
    apply le_trans _ (mult l ml b v)
    apply tallyMono
    intro A _ p
    change g.b A = b ∧ (l ∈ g.witnesses A ∧ g.hidden A l) ∧
      g.birth A < v ∧ v < g.finish A l at p
    exact ⟨p.1,p.2.1.1,Nat.le_of_lt p.2.2.1,Nat.le_of_lt p.2.2.2⟩
  · intro A ma bad
    obtain ⟨u,v,su,uv,vt,high⟩ := dir.detects A ma l bad.1 bad.2
    have endpt := endpoint g m δ geo dir ml ma bad.1
    refine ⟨u,v,su,uv,vt,?_⟩
    change δ l (g.birth A) (g.finish A l) + (W-g.H-2*r)*g.b A < δ l u v
    grind

/-- The same hidden incidences counted first on each witness list,
    then on each physical row. No reweighting by the number of marks. -/
theorem transpose (nr : g.rows.Nodup)
    (nw : ∀ A ∈ g.marks, (g.witnesses A).Nodup)
    (rows : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, l ∈ g.rows) :
    tot g.marks (fun A => g.b A * tally (g.witnesses A) (g.hidden A)) =
      tot g.rows (fun l => tot g.marks (fun A =>
        takeIf (l ∈ g.witnesses A ∧ g.hidden A l) (g.b A))) := by
  rw [Cross.swap]
  apply totCong
  intro A ma
  let P := fun w l => w = l ∧ g.hidden A w
  have unit : (0:R) ≤ 1 := by grind
  have diag : (tally (g.witnesses A) (g.hidden A) : R) =
      tot (g.witnesses A) (fun w => tot g.rows (fun l => takeIf (P w l) 1)) := by
    apply totCong
    intro w mw
    rw [uniqueSum _ nr _ unit (fun _ _ _ _ h h' => h.1.symm.trans h'.1)]
    have iff : (∃ l ∈ g.rows, P w l) ↔ g.hidden A w :=
      ⟨fun ⟨_,_,h⟩ => h.2,fun h => ⟨w,rows A ma w mw,rfl,h⟩⟩
    rw [propext iff]
  rw [diag,Cross.swap,← Cross.times]
  apply totCong
  intro l _
  rw [uniqueSum _ (nw A ma) _ unit (fun _ _ _ _ h h' => h.1.trans h'.1.symm)]
  have iff : (∃ w ∈ g.witnesses A, P w l) ↔ l ∈ g.witnesses A ∧ g.hidden A l := by
    constructor
    · rintro ⟨w,mw,rfl,h⟩
      exact ⟨mw,h⟩
    · exact fun h => ⟨l,h.1,rfl,h.2⟩
  rw [propext iff]
  unfold takeIf
  split <;> grind

#print axioms endpoint
#print axioms conditions
#print axioms transpose


/-- The literal excursion argument required by Scene.canonicalCuts and
    Scene.transfer. Only the assigned lengths on whole rows are summed
    in the input. The interval multiplicity comes from the visit geometry. -/
theorem hidden (geo : g.Geometry m θ r) (dir : Directed g m δ W)
    (pr : 4*r ≤ θ) (pt : 0 < θ) (ph : 0 ≤ g.H) (pc : 0 ≤ c)
    (size : 2*θ + 2*g.H ≤ c*θ)
    (pa : 0 < W-g.H-2*r) (margin : 8*c ≤ W-g.H-2*r)
    (nr : g.rows.Nodup) (nm : g.marks.Nodup)
    (nw : ∀ A ∈ g.marks, (g.witnesses A).Nodup)
    (rows : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, l ∈ g.rows)
    (gap : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.b A < g.b B → 2*g.b A ≤ g.b B)
    (N : Row → Nat) (ends : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, g.finish A l ≤ N l)
    (length : tot g.rows (fun l => m.arc l (N l) - m.arc l 0) ≤ L) :
    tot g.marks (fun A => g.b A * tally (g.witnesses A) (g.hidden A)) ≤ L := by
  rw [transpose g nr nw rows]
  apply le_trans _ length
  apply Cross.mono
  intro l ml
  have mult := g.multiplicity m geo nm pr pt ph pc size
  have h := conditions g m δ geo dir pa pc mult gap ml
  have cost := (onRow g m δ l).row h (N l) (fun x mx hx => ends x mx l hx.1)
  let bill := tot g.marks (fun A => takeIf (l ∈ g.witnesses A ∧ g.hidden A l) (g.b A))
  change (W-g.H-2*r)*bill ≤ 8*c*(m.arc l (N l) - m.arc l 0) at cost
  have nonneg : 0 ≤ m.arc l (N l) - m.arc l 0 := by
    have := geo.mono l 0 (N l) (Nat.zero_le _)
    grind
  have upper := OrderedRing.mul_le_mul_of_nonneg_right margin nonneg
  change bill ≤ m.arc l (N l) - m.arc l 0
  by_cases bad : m.arc l (N l) - m.arc l 0 < bill
  · have := OrderedRing.mul_lt_mul_of_pos_left bad pa
    grind
  · grind

theorem factor (pr : 4*r ≤ θ) (pt : 0 < θ) (tiny : θ ≤ 1)
    (ph : 0 ≤ g.H) (pc : 0 ≤ c) (size : 2*θ + 2*g.H ≤ c*θ)
    (rate : W = 100*c) :
    0 < W-g.H-2*r ∧ 8*c ≤ W-g.H-2*r := by
  have := OrderedRing.mul_le_mul_of_nonneg_left tiny pc
  grind

#print axioms hidden
#print axioms factor

variable {I : Type} (Q : R) (is : List I) (U : R) (home : E → I)
  (d : Distances R M E Row) (ref : I → Refinement R M Row)
  {γ T F : R}

/-- Glue to the lemma 7 proof. Neither a hidden-weight bound nor a
    transfer budget is assumed. The primitive total is row arclength. -/
theorem transfer (hp : Height.Params U d.r γ T c F Q)
    (path : g.PathData m d δ) (dir : Directed g m δ d.W)
    (h : g.LocalData Q home d) (geo : g.Geometry m θ d.r) (proj : g.Projection Q m d θ)
    (pt : 0 < θ) (tiny : θ ≤ 1) (ph : 0 ≤ g.H) (size : 2*θ + 2*g.H ≤ c*θ)
    (rate : d.W = 100*c)
    (nd : is.Nodup) (nr : g.rows.Nodup) (nm : g.marks.Nodup) (nl : g.labels.Nodup)
    (nw : ∀ A ∈ g.marks, (g.witnesses A).Nodup)
    (num : ∀ A ∈ g.marks, U ≤ countR (g.witnesses A))
    (gap : ∀ A ∈ g.marks, ∀ B ∈ g.marks, g.b A < g.b B → 2*g.b A ≤ g.b B)
    (used : ∀ e ∈ g.labels, ∃ A ∈ g.marks, g.uses A = e)
    (classes : ∀ e ∈ g.labels, home e ∈ is)
    (pop : ∀ C ∈ g.marks, countR (g.ball C) ≤ T)
    (supp : g.overlap F)
    (N : Row → Nat) (ends : ∀ A ∈ g.marks, ∀ l ∈ g.witnesses A, g.finish A l ≤ N l)
    (length : tot g.rows (fun l => m.arc l (N l) - m.arc l 0) ≤ L)
    (bound : countR is ≤ 512*γ)
    (hits : ∀ j ∈ is, g.FirstHits Q m U home j d ref L) :
    U * tot g.marks g.b ≤ 2^92 * (γ*L + U*tot g.labels g.be) := by
  obtain ⟨pa,margin⟩ := factor g proj.radius pt tiny ph hp.mult size rate
  have lost := hidden g m δ geo dir proj.radius pt ph hp.mult size pa margin
    nr nm nw h.witnessRows gap N ends length
  have pl : 0 ≤ L := by
    apply le_trans _ length
    apply sumPos
    intro l _
    have := geo.mono l 0 (N l) (Nat.zero_le _)
    grind
  exact g.transfer Q is m U home d ref hp path h geo proj pt ph size nd nr nm nl nw num
    gap used classes pop supp lost pl bound hits

#print axioms transfer
end Hidden
end Detour

