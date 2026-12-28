/-
Lemma 7, the recipient and switching argument, over a linearly ordered
commutative ring. The geometric input is listed in Laws. All marks,
labels and clean segments belong to one exponent residue class.
This file does not formalize arclength integration or the cut budget.
-/
import Std
open Lean.Grind Std
set_option maxHeartbeats 900000
namespace Transfer
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {M E S : Type}

/-- Data are the actual quantities after deletion/splitting. In particular
target A = r b_A, width A = 3 H' b_A, limit A = 10 H b_A. -/
structure Plan (R M E S : Type) where
  labels : List E
  birth : M → Nat
  last : E → Nat
  b : M → R
  be : E → R
  bs : S → R
  uses : M → E
  anchor : E → S
  target : M → R
  width : M → R
  lim : M → R
  covers : S → M → Prop
  f : M → E → R
  err : S → M → E → R

variable (p : Plan R M E S)
structure Laws : Prop where
  complete : ∀ A, p.uses A ∈ p.labels
  pos : ∀ A, 0 < p.b A
  small : ∀ A, 2*p.target A ≤ p.b A
  labelGap : ∀ A e, p.be e < p.b A → 200*p.be e ≤ p.b A
  fine : ∀ A B, p.b B < p.b A → 200*p.b B ≤ p.target A
  mono : ∀ A B, p.b B < p.b A → p.width B ≤ p.width A
  gap : ∀ A B, p.b B < p.b A →
    p.width B + 500*p.b B + 2*p.target A ≤ p.lim A
  separation : ∀ A B e, p.b A = p.b B → p.f A e ≤ 2*p.target A →
    p.f B e ≤ 2*p.target B → A = B
  clean : ∀ A s e, p.covers s A → p.bs s < p.b A →
    p.err s A e + p.f A e ≤ p.lim A → False
  valid : ∀ A, p.birth A ≤ p.last (p.uses A) ∧ p.be (p.uses A) = p.b A
  anchorScale : ∀ A, p.bs (p.anchor (p.uses A)) = p.b A
  anchorFit : ∀ A v, p.birth A ≤ p.birth v → p.birth v ≤ p.last (p.uses A) →
    p.covers (p.anchor (p.uses A)) v ∧
    p.err (p.anchor (p.uses A)) v (p.uses A) ≤ p.width A
  -- Both triangle inequalities use the old and new terminal projections
  -- at C, whose difference is at most f(C,e) + 66 b_C.
  metric : ∀ C A e, p.birth A ≤ p.birth C →
    p.f A (p.uses C) ≤ p.f A e + p.f C e + 66*p.b C ∧
    p.f A e ≤ p.f A (p.uses C) + p.f C e + 66*p.b C
  segmentMetric : ∀ C v s e, p.birth v ≤ p.birth C →
    p.err s v (p.uses C) ≤ p.err s v e + p.f C e + 66*p.b C

def Bridge (A : M) (e : E) (v : M) : Prop :=
  ∃ s, p.covers s v ∧ p.bs s ≤ p.b A ∧ p.err s v e ≤ p.width A + 500*p.be e

structure Candidate (A : M) (e : E) : Prop where
  scale : p.be e < p.b A
  time : p.birth A ≤ p.last e
  near : p.f A e ≤ 2*p.target A
  along : ∀ v, p.birth A ≤ p.birth v → p.birth v ≤ p.last e → Bridge p A e v

def Receives (A : M) (e : E) : Prop :=
  Candidate p A e ∧ ∀ C, Candidate p C e → p.b A ≤ p.b C

def Band (A : M) (y : R) (e : E) : Prop :=
  p.f A e ≤ y+200*p.be e ∧ y ≤ p.f A e+200*p.be e

theorem chronology (L : Laws p) {A C : M} {e : E}
    (a : Candidate p A e) (c : Candidate p C e) (lt : p.b C < p.b A) :
    p.birth A < p.birth C := by
  by_cases rev : p.birth C ≤ p.birth A
  · rcases c.along A rev a.time with ⟨s,hs,sz,er⟩
    have gap := L.gap A C lt
    have sc := c.scale
    have near := a.near
    exact False.elim (L.clean A s e hs (by grind) (by grind))
  · omega

theorem switchLabel (L : Laws p) {A C : M} {e : E} {y : R}
    (bound : y ≤ p.target A) (a : Candidate p A e)
    (band : Band p A y e) (c : Candidate p C e) (lt : p.b C < p.b A) :
    Candidate p A (p.uses C) ∧ Band p A y (p.uses C) := by
  have earlier := chronology p L a c lt
  have hC := c.near
  have hscale := c.scale
  have csmall := L.small C
  have cpos := L.pos C
  have jump := L.fine A C lt
  rcases L.valid C with ⟨hEnd,sz⟩
  rcases L.metric C A e (by omega) with ⟨h1,h2⟩
  rcases band with ⟨left,right⟩
  -- 200 b_e + 67 b_C ≤ 200 b_C needs a quantitative gap.
  have diff : 200*p.be e ≤ p.b C := by
    exact L.labelGap C e hscale
  have b' : Band p A y (p.uses C) := ⟨by grind,by grind⟩
  have near := b'.1
  refine ⟨⟨by grind, by omega, by grind, ?_⟩,b'⟩
  intro v av vu
  by_cases old : p.birth v ≤ p.birth C
  · have ce := c.time
    rcases a.along v av (by omega) with ⟨s,hs,sa,er⟩
    have h3 := L.segmentMetric C v s e old
    exact ⟨s,hs,sa,by grind⟩
  · rcases L.anchorFit C v (by omega) vu with ⟨hits,er⟩
    have eq := L.anchorScale C
    have mono := L.mono A C lt
    exact ⟨p.anchor (p.uses C), hits, by grind, by grind⟩

omit [LawfulOrderLT R] [OrderedRing R] in
theorem exclusive (L : Laws p) {A C : M} {e : E}
    (a : Receives p A e) (c : Receives p C e) : A = C := by
  have ac := a.2 C c.1
  have ca := c.2 A a.1
  exact L.separation A C e (by grind) a.1.near c.1.near

theorem maxOnList (w : E → R) (ok : E → Prop) (xs : List E)
    (ne : ∃ e, e ∈ xs ∧ ok e) :
    ∃ e, e ∈ xs ∧ ok e ∧ ∀ d, d ∈ xs → ok d → w d ≤ w e := by
  classical
  induction xs with
  | nil =>
    rcases ne with ⟨e,impossible,_⟩
    simp at impossible
  | cons a l ih =>
    by_cases rest : ∃ e, e ∈ l ∧ ok e
    · rcases ih rest with ⟨e,mem,yes,largest⟩
      by_cases better : ok a ∧ w e < w a
      · refine ⟨a,by simp,better.1,?_⟩
        intro d md gd
        rcases List.mem_cons.mp md with eq|inl
        · grind
        · have aux := largest d inl gd
          grind
      · refine ⟨e,by simp [mem],yes,?_⟩
        intro d md gd
        rcases List.mem_cons.mp md with eq|inl
        · grind
        · exact largest d inl gd
    · rcases ne with ⟨e,mem,yes⟩
      refine ⟨e,mem,yes,?_⟩
      intro d md gd
      have eqa : e=a := by
        rcases List.mem_cons.mp mem with eq|hm
        · exact eq
        · exact False.elim (rest ⟨e,hm,yes⟩)
      rcases List.mem_cons.mp md with eq|hm
      · grind
      · exact False.elim (rest ⟨d,hm,gd⟩)

theorem finalRecipient (L : Laws p) {A : M} {y : R} {e : E}
    (bound : y ≤ p.target A) (mem : e ∈ p.labels)
    (a : Candidate p A e) (band : Band p A y e) :
    ∃ d, d ∈ p.labels ∧ Receives p A d ∧ Band p A y d ∧
      ∀ C, Receives p C d → A=C := by
  let ok : E → Prop := fun f => Candidate p A f ∧ Band p A y f
  rcases maxOnList p.be ok p.labels ⟨e,mem,a,band⟩ with ⟨d,dm,good,best⟩
  have unique : Receives p A d := by
    refine ⟨good.1,?_⟩
    intro C c
    by_cases small : p.b C < p.b A
    · have next := switchLabel p L bound good.1 good.2 c small
      have le := best (p.uses C) (L.complete C) next
      have sc := c.scale
      have sz := (L.valid C).2
      grind
    · grind
  exact ⟨d,dm,unique,good.2,fun C c => exclusive p L unique c⟩

/-- Start with a common height point on two surviving rows. The input
bridge through B is the retained full segment of A, whose errors come
from Lemma 6. The terminal part of the bridge is derived here. -/
theorem payOverlap (L : Laws p) {A B : M} {y : R}
    (bound : y ≤ p.target A) (smaller : p.b B < p.b A)
    (order : p.birth A ≤ p.birth B)
    (point1 : p.f A (p.uses B) ≤ y+67*p.b B)
    (point2 : y ≤ p.f A (p.uses B)+67*p.b B)
    (first : ∀ v, p.birth A ≤ p.birth v → p.birth v ≤ p.birth B →
       ∃ s, p.covers s v ∧ p.bs s ≤ p.b A ∧
           p.err s v (p.uses B) ≤ p.width A + 67*p.b B) :
    ∃ d, d ∈ p.labels ∧ Receives p A d ∧ Band p A y d ∧
      ∀ C, Receives p C d → A=C := by
  have jump := L.fine A B smaller
  have pos := L.pos B
  rcases L.valid B with ⟨last,scale⟩
  have cand : Candidate p A (p.uses B) := by
    refine ⟨by grind,by omega,by grind,?_⟩
    intro v start finish
    by_cases h : p.birth v ≤ p.birth B
    · rcases first v start h with ⟨s,cov,size,err⟩
      exact ⟨s,cov,size,by grind⟩
    · rcases L.anchorFit B v (by omega) finish with ⟨cov,err⟩
      have sz := L.anchorScale B
      have inc := L.mono A B smaller
      exact ⟨p.anchor (p.uses B),cov,by grind,by grind⟩
  exact finalRecipient p L bound (L.complete B) cand ⟨by grind,by grind⟩

#print axioms payOverlap
#print axioms chronology
#print axioms switchLabel
#print axioms exclusive
#print axioms finalRecipient
end Transfer
