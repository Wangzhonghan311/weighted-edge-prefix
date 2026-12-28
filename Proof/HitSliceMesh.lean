module

public import Proof.HitSliceFinite
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! A finite, simultaneous time grid for all rows and all classes.
Grid positions after the final index are held at the end of the row. -/
noncomputable section
namespace HitSlice
open Height Set
set_option maxHeartbeats 800000

structure Mesh (T : ℝ) where
  last : ℕ
  read : ℕ → ℝ
  rank : ℝ → ℕ
  mono : Monotone read
  strict : ∀ {j k}, j < k → k ≤ last → read j < read k
  bound : ∀ x, rank x ≤ last
  range : ∀ j, read j ∈ Icc 0 T
  start : read 0 = 0
  stop : read last = T

namespace Mesh
variable {T : ℝ} (q : Mesh T)
def Has (x : ℝ) := q.read (q.rank x) = x

theorem le {x y : ℝ} (hx : q.Has x) (hy : q.Has y) :
    q.rank x ≤ q.rank y ↔ x ≤ y := by
  constructor
  · intro h
    exact hx.ge.trans ((q.mono h).trans hy.le)
  · intro h
    by_contra! p
    exact (q.strict p (q.bound _)).not_ge (hx.le.trans (h.trans hy.ge))

theorem lt {x y : ℝ} (hx : q.Has x) (hy : q.Has y) :
    q.rank x < q.rank y ↔ x < y := by
  rw [← not_le, q.le hy hx, not_le]

theorem bracket {f : ℝ → ℝ} {a b s p t : ℝ} {c : Cell ℝ}
    (ha : q.Has a) (hb : q.Has b) (hs : q.Has s) (hp : q.Has p) (ht : q.Has t)
    (br : Bracket f a b c s p t) :
    Bracket (fun j => f (q.read j)) (q.rank a) (q.rank b) c
      (q.rank s) (q.rank p) (q.rank t) := by
  obtain ⟨as',sp,pt,tb,es,ep,et,int⟩ := br
  refine ⟨(q.le ha hs).mpr as',(q.lt hs hp).mpr sp,(q.lt hp ht).mpr pt,
    (q.le ht hb).mpr tb,(congrArg f hs).trans es,(congrArg f hp).trans ep,
    (congrArg f ht).trans et,?_⟩
  intro u su ut
  exact int _ (hs.ge.trans_lt (q.strict su (ut.le.trans (q.bound _))))
    ((q.strict ut (q.bound _)).trans_le ht.le)

/-- Elements outside [0,T] are ignored. This allows arbitrary defaults
for non-witness pairs and for cells of unused marks. -/
theorem build (pos : 0 ≤ T) (xs : List ℝ) :
    ∃ q : Mesh T, ∀ x ∈ xs, x ∈ Icc 0 T → q.Has x := by
  classical
  let S : Finset ℝ := insert 0 (insert T (xs.toFinset.filter fun x => x ∈ Icc 0 T))
  have z : (0:ℝ) ∈ S := Finset.mem_insert_self ..
  have t : T ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have inside : ∀ x ∈ S, x ∈ Icc 0 T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact ⟨le_rfl,pos⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · exact ⟨pos,le_rfl⟩
    exact (Finset.mem_filter.mp h).2
  have hn := Finset.card_pos.mpr (show S.Nonempty from ⟨_,z⟩)
  let K := S.card - 1
  let idx (j : ℕ) : Fin S.card := ⟨min j K,by dsimp [K]; omega⟩
  let f := S.orderIsoOfFin rfl
  let read (j : ℕ) := (f (idx j)).val
  let rank (x : ℝ) := if h : x ∈ S then (f.symm ⟨x,h⟩).val else 0
  have bound (x : ℝ) : rank x ≤ K := by
    unfold rank K
    split
    · exact Nat.le_sub_one_of_lt (Fin.isLt _)
    · exact Nat.zero_le _
  have ex (x : ℝ) (hx : x ∈ S) : read (rank x) = x := by
    have eq : idx (rank x) = f.symm ⟨x,hx⟩ := by
      apply Fin.ext
      change min (rank x) K = _
      rw [min_eq_left (bound x)]; simp only [rank,dite_eq_left hx]
    unfold read
    rw [eq,f.apply_symm_apply]
  have mono : Monotone read := fun _ _ h =>
    f.monotone (show idx _ ≤ idx _ from min_le_min h le_rfl)
  have strict : ∀ {j k : ℕ}, j < k → k ≤ K → read j < read k := by
    intro j k h hk
    apply f.strictMono
    change min j K < min k K
    rwa [min_eq_left hk,min_eq_left (h.le.trans hk)]
  have rg (j : ℕ) := inside _ (f (idx j)).property
  have start : read 0 = 0 := le_antisymm
    ((mono (Nat.zero_le (rank 0))).trans (ex 0 z).le) (rg 0).1
  have stop : read K = T := le_antisymm (rg K).2 ((ex T t).ge.trans (mono (bound T)))
  refine ⟨⟨K,read,rank,mono,strict,bound,rg,start,stop⟩,?_⟩
  intro x hx xr
  exact ex x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,xr⟩)))
end Mesh

/-- Data before choosing any event ranks, valid independently of
the assignment to residue classes and of surviving-label choices. -/
structure Traces (M E Row : Type) where
  marks : List M
  labels : List E
  rows : M → List Row
  birth : M → ℝ
  visit : M → Row → ℝ
  finish : M → Row → ℝ
  err : M → Row → ℝ → ℝ
  low : M → E → ℝ
  high : M → E → ℝ
  top : M → ℝ

namespace Traces
variable {M E Row : Type} (a : Traces M E Row) (T : ℝ)

structure Ready : Prop where
  pos : 0 ≤ T
  born : ∀ A ∈ a.marks, a.birth A ∈ Icc 0 T
  ht : ∀ A ∈ a.marks, 0 ≤ a.top A
  valid : ∀ A ∈ a.marks, ∀ l ∈ a.rows A,
    a.birth A ≤ a.visit A l ∧ a.visit A l ≤ a.finish A l ∧ a.finish A l ≤ T ∧
    ContinuousOn (a.err A l) (Icc (a.visit A l) (a.finish A l)) ∧
    a.err A l (a.visit A l) ≤ a.top A / 4 ∧ a.err A l (a.finish A l) = a.top A

def heights (A : M) :=
  (a.labels.flatMap fun e => [a.low A e,a.high A e]) ++
    a.marks.flatMap fun B => (a.rows B).flatMap fun l =>
      [a.err A l (a.visit B l),a.err A l (a.finish B l)]

structure Grid where
  q : Mesh T
  cs : M → List (Cell ℝ)
  chain : ∀ A ∈ a.marks, Chain (a.top A/4) (a.top A) (cs A)
  cuts : ∀ A ∈ a.marks, ∀ c ∈ cs A, ∀ x ∈ a.heights A, Cut c x
  birth : ∀ A ∈ a.marks, q.Has (a.birth A)
  ends : ∀ A ∈ a.marks, ∀ l ∈ a.rows A, q.Has (a.visit A l) ∧ q.Has (a.finish A l)
  runs : ∀ A ∈ a.marks, ∀ l ∈ a.rows A, ∀ c ∈ cs A,
    ∃ s p t, Bracket (fun j => a.err A l (q.read j))
      (q.rank (a.visit A l)) (q.rank (a.finish A l)) c s p t

theorem grid (h : a.Ready T) : Nonempty (a.Grid T) := by
  classical
  have split (A : M) : ∃ cs : List (Cell ℝ), A ∈ a.marks →
      Chain (a.top A/4) (a.top A) cs ∧ ∀ c ∈ cs, ∀ x ∈ a.heights A, Cut c x := by
    by_cases ma : A ∈ a.marks
    · obtain ⟨cs,hc⟩ := subdivide (a.heights A)
        (show a.top A/4 ≤ a.top A by linarith [h.ht A ma])
      exact ⟨cs,fun _ => hc⟩
    · exact ⟨[],fun b => False.elim (ma b)⟩
  choose cs spec using split
  have pass (A : M) (l : Row) (c : Cell ℝ) : ∃ s p t : ℝ,
      A ∈ a.marks → l ∈ a.rows A → c ∈ cs A →
      Bracket (a.err A l) (a.visit A l) (a.finish A l) c s p t := by
    by_cases ok : A ∈ a.marks ∧ l ∈ a.rows A ∧ c ∈ cs A
    · obtain ⟨ma,ml,mc⟩ := ok
      obtain ⟨_,ord,_,cont,left,right⟩ := h.valid A ma l ml
      obtain ⟨lo,y,z,hi⟩ := (spec A ma).1.props.2.2.2 c mc
      obtain ⟨s,p,t,b⟩ := crossing ord cont (left.trans lo) y z (hi.trans right.ge)
      exact ⟨s,p,t,fun _ _ _ => b⟩
    · exact ⟨0,0,0,fun ma ml mc => False.elim (ok ⟨ma,ml,mc⟩)⟩
  choose s p t br using pass
  let events := a.marks.flatMap fun A => a.birth A ::
    (a.rows A).flatMap fun l => a.visit A l :: a.finish A l ::
      (cs A).flatMap fun c => [s A l c,p A l c,t A l c]
  obtain ⟨q,u⟩ := Mesh.build h.pos events
  have ends (A : M) (ma : A ∈ a.marks) (l : Row) (ml : l ∈ a.rows A) :
      q.Has (a.visit A l) ∧ q.Has (a.finish A l) := by
    obtain ⟨bv,vf,ft,_⟩ := h.valid A ma l ml
    have z := (h.born A ma).1.trans bv
    constructor
    · exact u _ (List.mem_flatMap.mpr ⟨A,ma,List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨l,ml,List.mem_cons_self⟩)⟩) ⟨z,vf.trans ft⟩
    · exact u _ (List.mem_flatMap.mpr ⟨A,ma,List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨l,ml,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩)
        ⟨z.trans vf,ft⟩
  refine ⟨⟨q,cs,fun A m => (spec A m).1,fun A m => (spec A m).2,
    fun A ma => u _ (List.mem_flatMap.mpr ⟨A,ma,List.mem_cons_self⟩) (h.born A ma),
    ends,?_⟩⟩
  intro A ma l ml c mc
  have b := br A l c ma ml mc
  obtain ⟨bv,_,ft,_⟩ := h.valid A ma l ml
  have zs := ((h.born A ma).1.trans bv).trans b.1
  have sp := b.2.1.le
  have pt := b.2.2.1.le
  have tt := b.2.2.2.1.trans ft
  have use (x : ℝ) (mem : x ∈ [s A l c,p A l c,t A l c]) (zx : 0 ≤ x) (xt : x ≤ T) :
      q.Has x :=
    u x (List.mem_flatMap.mpr ⟨A,ma,List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨l,ml,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨c,mc,mem⟩))⟩)⟩) ⟨zx,xt⟩
  have hs := use (s A l c) (by simp) zs (sp.trans (pt.trans tt))
  have hp := use (p A l c) (by simp) (zs.trans sp) (pt.trans tt)
  have ht := use (t A l c) (by simp) (zs.trans (sp.trans pt)) tt
  exact ⟨_,_,_,q.bracket (ends A ma l ml).1 (ends A ma l ml).2 hs hp ht b⟩

end Traces
end HitSlice
