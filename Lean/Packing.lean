/-
An independent check of Lemma 8 after rounding to fine grid points.
Use cumulative fine length as coordinate. Separate the interval lists by
the side of the marked endpoint and sort from that side. The running
budget F is 2^23 times cumulative excess, with constant interpolation
allowed at repeated coordinates. All estimates work over any linearly
ordered commutative ring. No maximal interval selection is used here.
-/
import Std
open Lean.Grind Std
set_option maxHeartbeats 1300000
namespace Packing
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

structure Arc (R : Type) where
  x : R
  y : R

def mass (b : R) : List (Arc R) → R
  | [] => 0
  | _::xs => b + mass b xs

def Sorted (d : R) (l : List (Arc R)) : Prop := l.Pairwise (fun a b =>
  a.x ≤ b.x ∧ (b.x < a.y → a.x+d ≤ b.x))

def Good (F : R → R) (d hi : R) (a : Arc R) : Prop :=
  a.y ≤ hi ∧ a.x + d ≤ a.y ∧ a.y-a.x+d ≤ F a.y-F a.x

/-- If the current budget begins past the next potential start, the
starts before it can cost at most the intervening length plus one d.
For an uncovered first start, move the cut to that interval's right end. -/
theorem sweep {F : R → R} {d hi : R}
    (hd : 0 ≤ d) (mono : ∀ a b, a ≤ b → F a ≤ F b)
    (l : List (Arc R)) (order : Sorted d l) (fits : ∀ a ∈ l, Good F d hi a) :
    ∀ z t, (∀ a ∈ l, z ≤ a.x) → t ≤ hi →
    (t ≤ z → mass d l ≤ F hi-F t) ∧
    (z < t → mass d l ≤ F hi-F t + (t-z)+d) := by
  induction l with
  | nil =>
    intro z t _ ht
    have := mono t hi ht
    rw [mass]
    grind
  | cons a l ih =>
    intro z t start ht
    have first := start a List.mem_cons_self
    obtain ⟨endok,long,pay⟩ := fits a List.mem_cons_self
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    have rest : ∀ b ∈ l, a.x+d ≤ b.x := by
      intro b yes
      have p := before b yes
      by_cases over : b.x<a.y
      · exact p.2 over
      · grind
    have next := ih tail (fun b ok => fits b (List.mem_cons_of_mem a ok)) (a.x+d)
    rw [mass]
    by_cases covered : a.x<t
    · have later := next t rest ht
      by_cases interval : t≤a.x+d
      · have := later.1 interval
        grind
      · have := later.2 (by grind)
        grind
    · have earlier := mono t a.x (by grind)
      have take := next a.y rest endok
      by_cases exactEnd : a.y≤a.x+d
      · have := take.1 exactEnd
        grind
      · have := take.2 (by grind)
        grind

theorem side {F : R → R} {d lo hi : R}
    (hd : 0 ≤ d) (mono : ∀ a b, a ≤ b → F a ≤ F b)
    (ok : lo ≤ hi) (l : List (Arc R)) (order : Sorted d l)
    (fits : ∀ a ∈ l, lo ≤ a.x ∧ Good F d hi a) :
    mass d l ≤ F hi - F lo :=
  (sweep hd mono l order (fun a h => (fits a h).2) lo lo
    (fun a h => (fits a h).1) ok).1 (by grind)

theorem cost {excess len b d : R} (p : 0 ≤ b) (h : d ≤ b)
    (a : b ≤ 30000*excess) (c : len ≤ excess+193*b) :
    len+d ≤ 8388608*excess := by grind

def InCell (E : R → R) (b d lo hi : R) (a : Arc R) :=
  lo≤a.x ∧ a.y≤hi ∧ a.x+d≤a.y ∧
  b ≤ 30000*(E a.y-E a.x) ∧ a.y-a.x ≤ (E a.y-E a.x)+193*b

theorem fromExcess {E : R → R} {d b lo hi : R}
    (hd : 0 ≤ d) (size : d ≤ b) (mono : ∀ a c, a ≤ c → E a ≤ E c)
    (ok : lo ≤ hi) (l : List (Arc R)) (order : Sorted d l)
    (fits : ∀ a ∈ l, InCell E b d lo hi a) :
    mass d l ≤ 8388608*(E hi-E lo) := by
  let F := fun t => 8388608 * E t
  have mo : ∀ a c, a ≤ c → F a ≤ F c := by
    intro a c r
    have := mono a c r
    unfold F; grind
  have clean : ∀ a ∈ l, lo ≤ a.x ∧ Good F d hi a := by
    intro a mem
    rcases fits a mem with ⟨t,u,v,e,g⟩
    have := cost (by grind) size e g
    refine ⟨t,u,v,?_⟩
    unfold F; grind
  have := side hd mo ok l order clean
  unfold F at this
  grind

def rev (a : Arc R) : Arc R := ⟨-a.y,-a.x⟩

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem revMass (d : R) (l : List (Arc R)) :
    mass d (l.map rev) = mass d l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,mass,ih]

theorem both {E : R → R} {d b lo hi : R}
    (hd : 0 ≤ d) (size : d ≤ b) (mono : ∀ a c, a ≤ c → E a ≤ E c)
    (ok : lo ≤ hi) (l r : List (Arc R))
    (leftOrder : Sorted d l) (rightOrder : Sorted d (r.map rev))
    (fits : ∀ a ∈ l++r, InCell E b d lo hi a) :
    mass d l + mass d r ≤ 16777216*(E hi-E lo) := by
  have left := fromExcess hd size mono ok l leftOrder
    (fun a h => fits a (List.mem_append_left _ h))
  let J := fun x => -E (-x)
  have jm : ∀ a c, a ≤ c → J a ≤ J c := by
    intro a c h
    have := mono (-c) (-a) (by grind)
    unfold J; grind
  have legal : ∀ a ∈ r.map rev, InCell J b d (-hi) (-lo) a := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a,ha,eq⟩
    subst x
    rcases fits a (List.mem_append_right _ ha) with ⟨t,u,v,e,g⟩
    unfold InCell J
    simp only [rev,show - -a.y=a.y by grind,show - -a.x=a.x by grind]
    grind
  have right := fromExcess hd size jm (by grind) (r.map rev) rightOrder legal
  rw [revMass] at right
  unfold J at right
  rw [show - -lo=lo by grind,show - -hi=hi by grind] at right
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem linear (k b : R) (l : List (Arc R)) : k*mass b l = mass (k*b) l := by
  induction l with
  | nil => rw [mass,mass]; grind
  | cons a l ih =>
    rw [mass,mass]
    grind

/-- Set 40d = theta*b. The bound 40*2^24 is below 2^31. -/
theorem captured {E : R → R} {d b lo hi theta : R}
    (hd : 0 ≤ d) (size : d ≤ b) (mesh : theta*b=40*d)
    (mono : ∀ a c, a ≤ c → E a ≤ E c)
    (ok : lo ≤ hi) (l r : List (Arc R))
    (leftOrder : Sorted d l) (rightOrder : Sorted d (r.map rev))
    (fits : ∀ a ∈ l++r, InCell E b d lo hi a) :
    theta*(mass b l+mass b r) ≤ 2147483648*(E hi-E lo) := by
  have budget := both hd size mono ok l r leftOrder rightOrder fits
  have identity (s : List (Arc R)) : theta*mass b s=40*mass d s := by
    rw [linear theta b s,linear 40 d s,mesh]
  have left := identity l
  have right := identity r
  have e := mono lo hi ok
  have sum : theta*(mass b l+mass b r) = theta*mass b l+theta*mass b r := by grind
  grind

#print axioms sweep
#print axioms fromExcess
#print axioms both
#print axioms captured
end Packing
