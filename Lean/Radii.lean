import Std
open Lean.Grind Std
set_option maxHeartbeats 800000
namespace Check
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
structure Pass (D K a c d L z : R) : Prop where
  nonneg : 0 ≤ z
  distance : d ≤ z
  lowers : a - c ≤ z
  raises : c - a ≤ D*z
  lag : L ≤ D*z ∨ a ≤ K*z
theorem backwards {D K a a' c d d' L z u v r : R}
    (Klarge : 8*(1+D) ≤ K) (Kpos : 1 ≤ K)
    (b : 0 ≤ u) (inc : a ≤ a'+u) (dec : a' ≤ a+D*u)
    (cost : d ≤ d'+u) (tri : r ≤ d'+L) (share : 8*r<a' → v ≤ D*u)
    (hs : Pass D K a' c d' L z) : Pass D K a c d (L+v) (z+u) := by
  rcases hs with ⟨h0,h1,h2,h3,h4⟩
  refine ⟨by grind,by grind,by grind,?_,?_⟩
  · have hmul : D*(z+u)=D*z+D*u := by grind
    grind
  · by_cases cap : a≤K*(z+u)
    · exact Or.inr cap
    · have hu := OrderedRing.mul_le_mul_of_nonneg_right Kpos b
      have aux : K*(z+u)=K*z+K*u := by grind
      have small : K*z<a' := by grind
      have wait : L ≤ D*z := by grind
      have hk := OrderedRing.mul_le_mul_of_nonneg_right Klarge h0
      have eq : 8*(1+D)*z=8*z+8*(D*z) := by grind
      have hit := share (by grind)
      have dm : D*(z+u)=D*z+D*u := by grind
      exact Or.inl (by grind)
#print axioms backwards

section Fixed
variable {A : Type} {B : Type}
def Enough (u : Nat) (score : A → B → Prop) : Prop :=
  ∃ f : Fin u → A, (∀ i j, f i = f j → i = j) ∧ ∀ i, ∃ t, score (f i) t

theorem Enough.weaken {u : Nat} {p q : A → B → Prop}
    (h : Enough u p) (rel : ∀ a b, p a b → q a b) : Enough u q := by
  rcases h with ⟨f,inj,w⟩
  refine ⟨f,inj,?_⟩
  intro i
  rcases w i with ⟨t,ht⟩
  exact ⟨t,rel _ _ ht⟩

def AtMost (u : Nat) (old cap z : R) (score : R → A → B → Prop) : Prop :=
  old ≤ z ∨ cap ≤ z ∨ Enough u (score z)

theorem preserveRank {u : Nat} {old old' cap z loss : R}
    {score score' : R → A → B → Prop}
    (nonneg : 0 ≤ loss) (prev : old ≤ old'+loss)
    (each : ∀ a t, score' z a t → score (z+loss) a t)
    (h : AtMost u old' cap z score') :
    AtMost u old cap (z+loss) score := by
  rcases h with ho|hc|he
  · exact Or.inl (by grind)
  · exact Or.inr (Or.inl (by grind))
  · exact Or.inr (Or.inr (he.weaken each))

theorem rawWitnesses {u : Nat} {old cap z : R}
    {score : R → A → B → Prop} (ho : z < old) (hc : z < cap)
    (h : AtMost u old cap z score) : Enough u (score z) := by
  rcases h with h|h|h
  · exfalso; grind
  · exfalso; grind
  · exact h

theorem monotoneScore {D K a c d L z big : R}
    (hd : 0 ≤ D) (hk : 0 ≤ K) (le : z ≤ big)
    (h : Pass D K a c d L z) : Pass D K a c d L big := by
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left le hd
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left le hk
  rcases h with ⟨h0,hD,hDown,hUp,hLag⟩
  exact ⟨by grind,by grind,by grind,by grind,by grind⟩

theorem horizontal {D K a a' c d d' L z v : R}
    (hd : 1 ≤ D) (hk : 1 ≤ K) (hv : 0 ≤ v)
    (hdist : d ≤ d'+v) (ha : a ≤ a'+v) (ha' : a' ≤ a+v)
    (h : Pass D K a' c d' L z) : Pass D K a c d L (z+v) := by
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right hd hv
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right hk hv
  have dmul : D*(z+v)=D*z+D*v := by grind
  have kmul : K*(z+v)=K*z+K*v := by grind
  rcases h with ⟨h0,hD,hDown,hUp,hLag⟩
  exact ⟨by grind,by grind,by grind,by grind,by grind⟩

theorem tinyDelay {D K a c d L z b : R}
    (hk : 0 ≤ K) (small : z ≤ b) (high : K*b < a)
    (h : Pass D K a c d L z) : L ≤ D*z := by
  have aux:=OrderedRing.mul_le_mul_of_nonneg_left small hk
  rcases h.lag with h1|h2
  · exact h1
  · exfalso; grind

end Fixed


/-- All k in the current test set (including earlier rounds) are used
simultaneously. E is the largest length in this step, u the individual
k length. At most one retained witness may be counted per physical row.
The predicate later and earlier encode the two time domains. -/
theorem allRoundsStep {A B I : Type} (old old' cap z E : R)
    (U : Nat) (D K a a' u : I → R)
    (c L : I → A → B → R) (v : I → A → R)
    (d d' : A → B → R) (r : A → R)
    (earlier later : B → Prop)
    (nest : ∀ t, later t → earlier t)
    (hd : ∀ k, 0 ≤ D k) (hk : ∀ k, 1 ≤ K k)
    (hlarge : ∀ k, 8*(1+D k) ≤ K k)
    (hu : ∀ k, 0 ≤ u k ∧ u k ≤ E)
    (hE : 0 ≤ E) (hOld : old ≤ old'+E)
    (ha : ∀ k, a k ≤ a' k+u k ∧ a' k ≤ a k+D k*u k)
    (hdist : ∀ k l t, later t → d l t ≤ d' l t+u k)
    (htri : ∀ k l t, later t → r l ≤ d' l t+L k l t)
    (hlist : ∀ k l, 8*r l<a' k → v k l≤D k*u k)
    (cert : AtMost U old' cap z (fun w l t => later t ∧
           ∀ k, Pass (D k) (K k) (a' k) (c k l t) (d' l t) (L k l t) w)) :
    AtMost U old cap (z+E) (fun w l t => earlier t ∧
           ∀ k, Pass (D k) (K k) (a k) (c k l t) (d l t) (L k l t+v k l) w) := by
  refine preserveRank hE hOld ?_ cert
  intro l t ht
  refine ⟨nest t ht.1,?_⟩
  intro k
  have smaller := backwards (hlarge k) (hk k) (hu k).1 (ha k).1 (ha k).2
    (hdist k l t ht.1) (htri k l t ht.1) (hlist k l) (ht.2 k)
  have key := (hu k).2
  have big := hk k
  exact monotoneScore (hd k) (by grind) (by grind) smaller

/-- Checking the same time always gives a certificate at the actual
distance. Thus any U rows strictly nearer than the updated radius
would have given a lower order statistic. -/
theorem atPresent {D K a c d : R} (hd : 1 ≤ D) (hk : 0 ≤ K)
    (h1 : 0 ≤ d) (h2 : a-c ≤ d) (h3 : c-a ≤ d) :
    Pass D K a c d 0 d := by
  have big := OrderedRing.mul_le_mul_of_nonneg_right hd h1
  have nonneg := OrderedRing.mul_nonneg hk h1
  exact ⟨h1,by grind,h2,by grind,Or.inl (by grind)⟩

/-- Drop across two successive levels of the threshold supplies the
positive lower radius in (23) and (29). -/
theorem strip {D K old actual d L z fromR to' gap : R}
    (prior : fromR ≤ old) (score : z ≤ to') (diff : gap+to' ≤ fromR)
    (h : Pass D K old actual d L z) :
    gap ≤ actual ∧ actual ≤ old+D*z := by
  have a := h.lowers
  have b := h.raises
  grind

#print axioms allRoundsStep
#print axioms atPresent
#print axioms strip

section Mixed
/-- At the common grid point, keep all tested old radii.
Index k here denotes the test using the old radius at k-1. -/
structure Pattern (D K read : Nat → R) (b : R) (i j : Nat) : Prop where
  inRange : i ≤ j
  above : ∃ a c d L z, K i*b < a ∧ z ≤ b ∧
    Pass (D i) (K i) a c d L z ∧ c - D i*b ≤ read i
  below : ∀ k, i < k → k ≤ j →
    ∃ a c d L z, a ≤ 193*b ∧ z ≤ b ∧ Pass (D k) (K k) a c d L z ∧
    read k ≤ c + D k*b

theorem excludeOrdered {D K read : Nat → R} {b : R} {i p j : Nat}
    (hb : 0 < b) (hd : 0 ≤ D p) (hk : 4*D p + 1024 ≤ K p)
    (hi : Pattern D K read b i j) (hp : Pattern D K read b p j)
    (ord : i < p) : False := by
  rcases hi.below p ord hp.inRange with ⟨a,c,d,L,z,h1,h2,h3,h4⟩
  rcases hp.above with ⟨v,x,y,w,r,h5,h6,h7,h8⟩
  have h9:=h3.raises
  have h10:=h7.lowers
  have h11:=OrderedRing.mul_le_mul_of_nonneg_left h2 hd
  have h12:=OrderedRing.mul_le_mul_of_nonneg_right hk (show 0≤b by grind)
  have h13 : (4*D p+1024)*b=4*(D p*b)+1024*b := by grind
  have h14 := OrderedRing.mul_nonneg hd (show 0≤b by grind)
  grind

theorem uniqueIndex {D K read : Nat → R} {b : R} {i p j : Nat}
    (hb : 0 < b) (hd : ∀ k, 0 ≤ D k) (hk : ∀ k, 4*D k + 1024 ≤ K k)
    (hi : Pattern D K read b i j) (hp : Pattern D K read b p j) : i=p := by
  have h1:=excludeOrdered hb (hd p) (hk p) hi hp
  have h2:=excludeOrdered hb (hd i) (hk i) hp hi
  exact Nat.le_antisymm (Nat.le_of_not_gt h2) (Nat.le_of_not_gt h1)
end Mixed

#print axioms horizontal
#print axioms preserveRank
#print axioms rawWitnesses
#print axioms tinyDelay
#print axioms uniqueIndex
end Check
