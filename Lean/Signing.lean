/-
Section 1. Once a feasible state tree exists, there is one list of
tagged columns, with the original ordered list as its first projection,
that works for all coordinates, all prefixes and all contiguous blocks.
The state set after each decision is its finite convex hull. The proof
below does not use the separation theorem or construct the price bound.
-/
import Std
open Lean.Grind Std
set_option maxHeartbeats 1400000
namespace Signing
variable {R I : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

def step (x v : I → R) (t : R) := fun i => x i + t*v i
def mix (p q : R) (x y : I → R) := fun i => p*x i+q*y i
def Within (B : R) (x : I → R) := ∀ i, -B ≤ x i ∧ x i ≤ B

inductive Tree (B : R) : List (I → R) → (I → R) → Prop
  | leaf {x} (ok : Within B x) : Tree B [] x
  | node {v vs x s} (ok : Within B x) (lo : -2 ≤ s) (hi : s ≤ 2)
      (pos : Tree B vs (step x v (s+1)))
      (neg : Tree B vs (step x v (s-1))) : Tree B (v::vs) x

inductive Hull (S : (I → R) → Prop) : (I → R) → Prop
  | pt {x} (h : S x) : Hull S x
  | avg {x y} (p q : R) (hp : 0 ≤ p) (hq : 0 ≤ q) (both : p+q=1)
      (hx : Hull S x) (hy : Hull S y) : Hull S (mix p q x y)

variable {B : R} {v x : I → R} {vs : List (I → R)}

theorem bounds {a b p q : R} (h1 : -B ≤ a ∧ a ≤ B)
    (h2 : -B ≤ b ∧ b ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q) (both : p+q=1) :
    -B ≤ p*a+q*b ∧ p*a+q*b ≤ B := by
  have ha := OrderedRing.mul_le_mul_of_nonneg_left h1.1 hp
  have hA := OrderedRing.mul_le_mul_of_nonneg_left h1.2 hp
  have hb := OrderedRing.mul_le_mul_of_nonneg_left h2.1 hq
  have hB := OrderedRing.mul_le_mul_of_nonneg_left h2.2 hq
  have ht : p*B+q*B=B := by
    rw [show p*B+q*B=(p+q)*B by grind, both]; grind
  have ht' : p*(-B)+q*(-B)= -B := by
    rw [show p*(-B)+q*(-B)=(p+q)*(-B) by grind, both]; grind
  grind

theorem current (h : Hull (Tree B vs) x) : Within B x := by
  induction h with
  | pt h => cases h <;> assumption
  | @avg u w p q hp hq both _ _ iu iw =>
    intro i
    exact bounds (iu i) (iw i) hp hq both

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem mixStep (p q a b c : R) (both : p+q=1) (x y v : I → R) :
    step (mix p q x y) v (p*a+q*b+c) =
      mix p q (step x v (a+c)) (step y v (b+c)) := by
  funext i
  have h : p*c*v i + q*c*v i = c*v i := by
    rw [show p*c*v i + q*c*v i=(p+q)*c*v i by grind,both]; grind
  unfold step mix
  grind

theorem branches (h : Hull (Tree B (v::vs)) x) :
    ∃ s : R, (-2 ≤ s ∧ s ≤ 2) ∧
      Hull (Tree B vs) (step x v (s+1)) ∧
      Hull (Tree B vs) (step x v (s-1)) := by
  induction h with
  | pt h =>
    cases h with
    | node _ lo hi plus minus =>
      exact ⟨_,⟨lo,hi⟩,.pt plus,.pt minus⟩
  | @avg u w p q hp hq both _ _ iu iw =>
    rcases iu with ⟨a,ha,pa,na⟩
    rcases iw with ⟨b,hb,pb,nb⟩
    refine ⟨p*a+q*b,bounds ha hb hp hq both,?_,?_⟩
    · rw [mixStep p q a b 1 both]
      exact .avg p q hp hq both pa pb
    · have eq : step (mix p q u w) v (p*a+q*b-1) =
          mix p q (step u v (a-1)) (step w v (b-1)) := by
        rw [show p*a+q*b-1=p*a+q*b+(-1) by grind,
            show a-1=a+(-1) by grind,show b-1=b+(-1) by grind]
        exact mixStep _ _ _ _ _ both _ _ _
      rw [eq]
      exact .avg p q hp hq both na nb

def sign (d : Bool) : R := if d then 1 else -1

theorem select (half : R) (eq : half+half=1) {s : R}
    (r : -2 ≤ s ∧ s ≤ 2) :
    ∃ (d : Bool) (p q : R), 0≤p ∧ 0≤q ∧ p+q=1 ∧
      s+(p-q)=sign d := by
  have hg : 0 ≤ half := by grind
  have choose (d : Bool) (a : R) (lo : -1≤a) (hi : a≤1) (prop : s+a=sign d) :
      ∃ (d : Bool) (p q : R), 0≤p ∧ 0≤q ∧ p+q=1 ∧ s+(p-q)=sign d := by
    have p0 := OrderedRing.mul_nonneg hg (show 0≤1+a by grind)
    have q0 := OrderedRing.mul_nonneg hg (show 0≤1-a by grind)
    have h : half*a+half*a = a := by
      rw [show half*a+half*a=(half+half)*a by grind, eq]; grind
    refine ⟨d,half*(1+a),half*(1-a),p0,q0,?_,?_⟩
    · grind
    · have z : half*(1+a)-half*(1-a)=a := by grind
      rw [z]; exact prop
  by_cases hi : 0≤s
  · exact choose true (1-s) (by grind) (by grind) (by simp [sign];grind)
  · exact choose false (-1-s) (by grind) (by grind) (by simp [sign];grind)

theorem next (half : R) (eq : half+half=1)
    (h : Hull (Tree B (v::vs)) x) :
    ∃ d : Bool, Hull (Tree B vs) (step x v (sign d)) := by
  rcases branches h with ⟨s,r,plus,minus⟩
  rcases select half eq r with ⟨d,p,q,hp,hq,both,offset⟩
  have exactStep : step x v (sign d) =
      mix p q (step x v (s+1)) (step x v (s-1)) := by
    funext i
    unfold step mix
    rw [← offset]
    have h1 : p*x i + q*x i = x i := by
      rw [show p*x i+q*x i=(p+q)*x i by grind, both]; grind
    have h2 : p*s*v i+q*s*v i = s*v i := by
      rw [show p*s*v i+q*s*v i=(p+q)*s*v i by grind,both]; grind
    grind
  exact ⟨d,exactStep.symm ▸ Hull.avg p q hp hq both plus minus⟩

abbrev Word (I R : Type) := List ((I → R) × Bool)
def run : Word I R → (I → R) → (I → R)
  | [], z => z
  | (u,d)::l, z => run l (step z u (sign d))

theorem allPrefixes (half : R) (eq : half+half=1)
    (h : Hull (Tree B vs) x) :
    ∃ w : Word I R, w.map Prod.fst=vs ∧
      ∀ a c, w=a++c → Within B (run a x) := by
  induction vs generalizing x with
  | nil =>
    refine ⟨[],rfl,?_⟩
    intro a c fact
    cases a with
    | nil => exact current h
    | cons => simp at fact
  | cons v vs ih =>
    rcases next half eq h with ⟨d,h'⟩
    rcases ih h' with ⟨w,list,good⟩
    refine ⟨(v,d)::w,by simp [list],?_⟩
    intro a c fact
    cases a with
    | nil => exact current h
    | cons y l =>
      simp only [List.cons_append,List.cons.injEq] at fact
      rw [← fact.1]
      exact good l c fact.2

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem append (a c : Word I R) (x : I → R) :
    run (a++c) x = run c (run a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons v a ih =>
    rcases v with ⟨v,d⟩
    exact ih _

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem diff (w : Word I R) (x y : I → R) (i : I) :
    run w x i-run w y i=x i-y i := by
  induction w generalizing x y with
  | nil => rfl
  | cons v w ih =>
    rcases v with ⟨v,d⟩
    simp only [run,ih,step]
    grind

theorem oneSigning (half : R) (eq : half+half=1)
    (h : Tree B vs (fun _ => 0)) :
    ∃ w : Word I R, w.map Prod.fst=vs ∧
      (∀ a c, w=a++c → Within B (run a (fun _ => 0))) ∧
      (∀ a b c, w=a++b++c → Within (2*B) (run b (fun _ => 0))) := by
  rcases allPrefixes half eq (.pt h) with ⟨w,hw,good⟩
  refine ⟨w,hw,good,?_⟩
  intro a b c order i
  have h1 := good a (b++c) (by rw [order,List.append_assoc])
  have h2 := good (a++b) c order
  rw [append] at h2
  have left := h1 i
  have right := h2 i
  have delta := diff b (run a (fun _ => 0)) (fun _ => 0) i
  grind

#print axioms branches
#print axioms select
#print axioms next
#print axioms allPrefixes
#print axioms oneSigning
end Signing
