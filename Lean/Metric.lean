/-
Lemma 5, finite determinant loss. Start with the actual signed children
of q/d and y/L. The proof works over any linearly ordered commutative
ring, with no division or convention for a zero parent. The projection
in the second tensor index has already been performed.
-/
import Std
open Lean.Grind Std
set_option maxHeartbeats 1800000
namespace Metric
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {I : Type}

def total (xs : List I) (f : I → R) : R :=
  xs.foldr (fun i t => f i + t) 0

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem cons (x : I) (xs : List I) (f : I → R) :
    total (x::xs) f = f x + total xs f := by rfl

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem nil (f : I → R) : total [] f = 0 := by rfl

theorem mono (xs : List I) {f h : I → R} (bounds : ∀ i, f i ≤ h i) :
    total xs f ≤ total xs h := by
  induction xs with
  | nil => rw [nil,nil]; grind
  | cons x xs ih =>
    rw [cons,cons]
    have := bounds x
    grind

theorem nonneg (xs : List I) (f : I → R) (positive : ∀ i, 0 ≤ f i) :
    0 ≤ total xs f := by
  induction xs with
  | nil => rw [nil]; grind
  | cons x xs ih =>
    rw [cons]
    have := positive x
    grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem add (xs : List I) (f h : I → R) :
    total xs (fun i => f i + h i) = total xs f + total xs h := by
  induction xs with
  | nil => rw [nil,nil,nil]; grind
  | cons x xs ih =>
    simp only [cons]
    grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem times (xs : List I) (a : R) (f : I → R) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => rw [nil,nil]; grind
  | cons x xs ih =>
    simp only [cons]
    grind

def box (xs ys : List I) (w : I → I → R) := total xs (fun i => total ys (w i))

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem constZero (xs : List I) :
    total xs (fun _ => (0:R)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons,ih]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem swap (xs ys : List I) (w : I → I → R) :
    box xs ys w = box ys xs (fun i j => w j i) := by
  unfold box
  induction xs with
  | nil => simp only [nil,constZero]
  | cons x xs ih =>
    rw [cons,ih]
    simp only [cons]
    exact (add ys (w x) (fun i => total xs (fun j => w j i))).symm

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem linear (xs : List I) (a : R) (f h : I → R) :
    total xs (fun i => a*f i+h i) = a*total xs f+total xs h := by
  rw [add xs (fun i => a*f i) h, times xs a f]

structure Data (R I : Type) where
  parents : List I
  mass : I → R
  loss : I → R
  par : I → R
  earn : I → R
  clip : I → R
  sign : I → Bool
  entry : I → I → R

variable (p : Data R I)
def W (i j : I) := p.entry i j + p.loss i * p.par j
def side (s : Bool) (i : I) : R := if p.sign i = s then p.clip i else 0

structure Input : Prop where
  mass0 : ∀ i, 0 ≤ p.mass i
  loss0 : ∀ i, 0 ≤ p.loss i
  par0 : ∀ i, 0 ≤ p.par i
  g0 : ∀ i, 0 ≤ p.earn i
  e0 : ∀ i j, 0 ≤ p.entry i j
  clip0 : ∀ i, 0 ≤ p.clip i
  clipped : ∀ i, p.clip i ≤ p.earn i ∧ p.clip i ≤ 4*p.mass i ∧
    (p.clip i=p.earn i ∨ p.clip i=4*p.mass i)
  rough : ∀ i j, p.earn i*p.mass j ≤ W p i j + (2*p.mass i)*p.par j
  aligned : ∀ i j, p.sign i = p.sign j →
    p.earn i*p.mass j ≤ W p i j ∨ p.earn j*p.mass i ≤ W p j i
  totalMass : 1 ≤ 2*total p.parents p.mass
  totalLoss : 262144*total p.parents p.loss ≤ 1
  totalPar : total p.parents p.par ≤ 1
  totalEarn : 7 < 15*total p.parents p.earn

theorem wpos (h : Input p) (i j : I) : 0 ≤ W p i j := by
  unfold W
  have := h.e0 i j
  have := OrderedRing.mul_nonneg (h.loss0 i) (h.par0 j)
  grind

theorem byRow (h : Input p) (i : I) :
    p.earn i ≤ 2*total p.parents (W p i)+p.clip i := by
  have aux := mono p.parents (f:=fun j => p.earn i*p.mass j)
    (h:=fun j => W p i j + (2*p.mass i)*p.par j) (h.rough i)
  rw [times p.parents (p.earn i) p.mass, add p.parents (W p i)
    (fun j => (2*p.mass i)*p.par j), times p.parents (2*p.mass i) p.par] at aux
  have wp := nonneg p.parents (W p i) (wpos p h i)
  have e := OrderedRing.mul_le_mul_of_nonneg_left h.totalMass (h.g0 i)
  have mp := h.mass0 i
  have m := OrderedRing.mul_le_mul_of_nonneg_left h.totalPar
    (show 0 ≤ 2*p.mass i by grind)
  have eq1 : p.earn i*(2*total p.parents p.mass) =
    2*(p.earn i*total p.parents p.mass) := by grind
  rcases (h.clipped i).2.2 with hi|hi
  · grind
  · grind

theorem pairSide (h : Input p) (i j : I) (small : p.earn i*p.mass j ≤ W p i j) : p.clip i * p.clip j ≤ 4*W p i j := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left
    (h.clipped j).2.1 (h.clip0 i)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right (h.clipped i).1 (h.mass0 j)
  have eq1 : p.clip i * (4*p.mass j) = 4*(p.clip i*p.mass j) := by grind
  grind

theorem pair (h : Input p) (i j : I) :
    side p true i * side p true j+side p false i * side p false j
    ≤ 4*(W p i j + W p j i) := by
  have wp := wpos p h i j
  have wq := wpos p h j i
  by_cases same : p.sign i = p.sign j
  · have prod : p.clip i * p.clip j ≤ 4*(W p i j+W p j i) := by
      rcases h.aligned i j same with smaller|smaller
      · have := pairSide p h i j smaller
        grind
      · have := pairSide p h j i smaller
        have eq : p.clip i*p.clip j=p.clip j*p.clip i := by grind
        grind
    unfold side
    cases hj : p.sign j <;> simp only [same,hj] <;> grind
  · unfold side
    cases hi : p.sign i <;> cases hj : p.sign j <;> grind

theorem byPairs (h : Input p) :
    total p.parents p.clip * total p.parents p.clip ≤ 16*box p.parents p.parents (W p) := by
  let xs := p.parents
  let f := side p true
  let k := side p false
  let w := W p
  have inner (i : I) : f i * total xs f + k i * total xs k ≤
         4*(total xs (w i) + total xs (fun j => w j i)) := by
    have aux := mono xs (f:=fun j => f i*f j+k i*k j)
      (h:=fun j => 4*(w i j+w j i)) (pair p h i)
    rw [add xs (fun j => f i*f j) (fun j => k i*k j),
        times xs (f i) f, times xs (k i) k,
        times xs 4 (fun j => w i j+w j i),
        add xs (w i) (fun j => w j i)] at aux
    exact aux
  have outer := mono xs (f:=fun i => total xs f*f i + total xs k*k i)
      (h:=fun i => 4*(total xs (w i) + total xs (fun j => w j i)))
      (by intro i; have := inner i
          have a : total xs f*f i=f i*total xs f := by grind
          have b : total xs k*k i=k i*total xs k := by grind
          rw [a,b]; exact this)
  rw [add xs (fun i => total xs f*f i) (fun i => total xs k*k i),
    times xs (total xs f) f, times xs (total xs k) k,
    times xs 4 (fun i => total xs (w i) + total xs (fun j => w j i)),
    add xs (fun i => total xs (w i)) (fun i => total xs (fun j => w j i))] at outer
  have sy := swap xs xs w
  unfold box at sy
  rw [← sy] at outer
  have parts : p.clip = fun i => f i+k i := by
    funext i
    change p.clip i = side p true i + side p false i
    unfold side
    cases hh : p.sign i <;> grind
  have eps : total xs p.clip = total xs f + total xs k := by
    calc
      _ = total xs (fun i => f i+k i) := congrArg (total xs) parts
      _ = _ := add xs f k
  have sq : 0 ≤ (total xs f-total xs k)*(total xs f-total xs k) :=
    by have sq0 := OrderedRing.sq_nonneg (a:=total xs f-total xs k)
       grind
  change total xs p.clip*total xs p.clip ≤ 16*total xs (fun i => total xs (w i))
  rw [eps]
  grind

theorem gain (h : Input p) : 256*box p.parents p.parents p.entry > 1 := by
  let xs := p.parents
  have row := mono xs (f:=p.earn) (h:=fun i => 2*total xs (W p i)+p.clip i)
    (byRow p h)
  rw [linear xs 2 (fun i => total xs (W p i)) p.clip] at row
  have eq : box xs xs (W p) = box xs xs p.entry +
                  total xs p.par*total xs p.loss := by
    have inner : (fun i => total xs (W p i)) =
                 fun i => total xs (p.entry i)+ total xs p.par * p.loss i := by
      funext i
      change total xs (fun j => p.entry i j + p.loss i*p.par j) = _
      rw [add xs (p.entry i) (fun j => p.loss i*p.par j),
          times xs (p.loss i) p.par]
      grind
    unfold box
    rw [inner,add xs (fun i => total xs (p.entry i))
      (fun i => total xs p.par*p.loss i), times xs (total xs p.par) p.loss]
  have e := h.totalEarn
  have lower : 1 < 128*box xs xs (W p) := by
    by_cases test : 1 < 128*box xs xs (W p)
    · exact test
    · change 7 < 15*total xs p.earn at e
      change total xs p.earn ≤ 2*box xs xs (W p) + total xs p.clip at row
      have g : 2 < 5*total xs p.clip := by grind
      have sq := byPairs p h
      change total xs p.clip * total xs p.clip ≤ 16*box xs xs (W p) at sq
      have pos := OrderedRing.mul_nonneg
        (show 0≤5*total xs p.clip-2 by grind) (show 0≤5*total xs p.clip+2 by grind)
      have prod : (5*total xs p.clip-2)*(5*total xs p.clip+2) =
          25*(total xs p.clip*total xs p.clip)-4 := by grind
      grind
  have err := OrderedRing.mul_le_mul_of_nonneg_right h.totalPar
    (nonneg xs p.loss h.loss0)
  have ep := h.totalLoss
  change total xs p.par*total xs p.loss ≤ 1*total xs p.loss at err
  change 262144*total xs p.loss ≤ 1 at ep
  change 256*box xs xs p.entry > 1
  grind

variable [DecidableLE R]

def av (x : R) : R := if 0 ≤ x then x else -x
theorem av0 (x : R) : 0 ≤ av x := by unfold av; split <;> grind
theorem triangle (a b : R) : av (a+b) ≤ av a + av b := by
  unfold av; split <;> split <;> split <;> grind
theorem avneg (a : R) : av (-a) = av a := by
  unfold av; split <;> split <;> grind
theorem prod (a b : R) : av (a*b) = av a*av b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have := OrderedRing.mul_nonneg ha hb
      unfold av; grind
    · have := OrderedRing.mul_nonneg ha (show 0≤ -b by grind)
      simp only [av, ite_eq_left ha,ite_eq_right hb]
      have eq : a* (-b) = -(a*b) := by grind
      rw [eq] at this ⊢
      split <;> grind
  · by_cases hb : 0 ≤ b
    · have := OrderedRing.mul_nonneg (show 0≤ -a by grind) hb
      simp only [av, ite_eq_right ha,ite_eq_left hb]
      have eq : -a*b = -(a*b) := by grind
      rw [eq] at this ⊢
      split <;> grind
    · have := OrderedRing.mul_nonneg (show 0≤ -a by grind) (show 0≤ -b by grind)
      unfold av; grind

theorem splitCost (a b : R) : av a ≤ av (a-b) + av b := by
  have h := triangle (a-b) b
  rw [show a-b+b=a by grind] at h
  exact h

theorem opposite (a b : R) : av (a-b) ≤ av a + av b := by
  have h := triangle a (-b)
  rw [show a+ -b=a-b by grind, avneg] at h
  exact h

theorem parallel (a b : R) (h : 0 ≤ a*b) :
    av (a-b) + av b = av a ∨ av (a-b) + av a = av b := by
  have e := prod a b
  have t : av (a*b)=a*b := by unfold av; grind
  rw [t] at e
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · unfold av; grind
    · by_cases zero : a=0
      · unfold av; grind
      · have hlt := OrderedRing.mul_lt_mul_of_pos_left
          (show b < 0 by grind) (show 0 < a by grind)
        grind
  · by_cases hb : 0 ≤ b
    · by_cases zero : b=0
      · unfold av; grind
      · have hlt := OrderedRing.mul_lt_mul_of_pos_right
          (show a < 0 by grind) (show 0 < b by grind)
        grind
    · unfold av; grind

def sideOf (x : R) : Bool := if 0 ≤ x then true else false
theorem agreeing (a b : R) (same : sideOf a = sideOf b) : 0 ≤ a*b := by
  by_cases h : 0≤a
  · have := OrderedRing.mul_nonneg h (show 0≤b by unfold sideOf at same; grind)
    exact this
  · have h' : 0≤ -b := by unfold sideOf at same; grind
    have := OrderedRing.mul_nonneg (show 0≤ -a by grind) h'
    grind

structure Children (R : Type) where
  q : R
  q' : R
  y : R
  y' : R

variable (x y : Children R)
def P := x.q+x.q'
def Y := x.y+x.y'
def d := av (x.q-x.q')
def charge := av x.q + av x.q'
def norm := av x.y + av x.y'
def gain0 := charge x - av (P x)
def loss0 := norm x - av (Y x)
def detLoss :=
  av (x.q*Y y-x.y*P y) + av (x.q'*Y y-x.y'*P y) - av (P x*Y y-Y x*P y)

theorem detNonneg : 0 ≤ detLoss x y := by
  have ht := triangle (x.q*Y y-x.y*P y) (x.q'*Y y-x.y'*P y)
  have eq : (x.q*Y y-x.y*P y)+(x.q'*Y y-x.y'*P y) = P x*Y y-Y x*P y := by
    unfold P Y; grind
  rw [eq] at ht
  unfold detLoss; grind

theorem bill : gain0 x*av (Y y)+av (P x*Y y) ≤
    detLoss x y+loss0 x*av (P y) + av (P x*Y y-Y x*P y)+av (Y x*P y) := by
  have hs := splitCost (x.q*Y y) (x.y*P y)
  have hs' := splitCost (x.q'*Y y) (x.y'*P y)
  rw [prod x.q (Y y),prod x.y (P y)] at hs
  rw [prod x.q' (Y y),prod x.y' (P y)] at hs'
  rw [prod (P x) (Y y),prod (Y x) (P y)]
  unfold detLoss gain0 charge loss0 norm
  grind

theorem roughLoss : gain0 x*av (Y y) ≤
    detLoss x y+loss0 x*av (P y) + (2*av (Y x))*av (P y) := by
  have h0 := bill x y
  have h1 := opposite (P x*Y y) (Y x*P y)
  have h2 := prod (Y x) (P y)
  have h3 : (2*av (Y x))*av (P y)=2*(av (Y x)*av (P y)) := by grind
  grind

theorem alignedLoss (hs : sideOf (P x*Y x) = sideOf (P y*Y y)) :
    gain0 x*av (Y y) ≤ detLoss x y+loss0 x*av (P y) ∨
    gain0 y*av (Y x) ≤ detLoss y x+loss0 y*av (P x) := by
  have nonneg := agreeing _ _ hs
  rw [show (P x*Y x)*(P y*Y y)=(P x*Y y)*(Y x*P y) by grind] at nonneg
  have h1 := bill x y
  have h2 := bill y x
  rw [show P y*Y x=Y x*P y by grind,show Y y*P x=P x*Y y by grind,
      show Y x*P y-P x*Y y= -(P x*Y y-Y x*P y) by grind,avneg] at h2
  have h3 := parallel _ _ nonneg
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableLE R] in
theorem subSum (xs : List I) (f h : I → R) :
    total xs (fun i => f i - h i) = total xs f - total xs h := by
  induction xs with
  | nil => rw [nil,nil,nil]; grind
  | cons x xs ih => simp only [cons]; grind

variable (xs : List I) (c : I → Children R)
def actual : Data R I where
  parents := xs
  mass i := av (Y (c i))
  loss i := loss0 (c i)
  par i := av (P (c i))
  earn i := gain0 (c i)
  clip i := if gain0 (c i) ≤ 4*av (Y (c i)) then gain0 (c i) else 4*av (Y (c i))
  sign i := sideOf (P (c i)*Y (c i))
  entry i j := detLoss (c i) (c j)

theorem actualInput
    (dn : total xs (fun i => d (c i)) = 1)
    (profit : 15*total xs (fun i => av (P (c i))) < 8)
    (yn : total xs (fun i => norm (c i)) = 1)
    (yloss : 262143 ≤ 262144*total xs (fun i => av (Y (c i)))) :
    Input (actual xs c) := by
  have gg (i : I) : 0 ≤ gain0 (c i) := by
    have ht := triangle (c i).q (c i).q'
    unfold gain0 charge P; grind
  have ll (i : I) : 0 ≤ loss0 (c i) := by
    have ht := triangle (c i).y (c i).y'
    unfold loss0 norm Y; grind
  constructor
  · exact fun i => av0 (Y (c i))
  · exact ll
  · exact fun i => av0 (P (c i))
  · exact gg
  · exact fun i j => detNonneg (c i) (c j)
  · intro i
    have := gg i
    have := av0 (Y (c i))
    simp only [actual]
    split <;> grind
  · intro i
    simp only [actual]
    split <;> grind
  · exact fun i j => roughLoss (c i) (c j)
  · exact fun i j => alignedLoss (c i) (c j)
  · change 1 ≤ 2*total xs (fun i => av (Y (c i)))
    grind
  · change 262144*total xs (fun i => norm (c i) - av (Y (c i))) ≤ 1
    rw [subSum xs (fun i => norm (c i)) (fun i => av (Y (c i)))]
    grind
  · change total xs (fun i => av (P (c i))) ≤ 1
    grind
  · have hc := mono xs (f:=fun i => av ((c i).q-(c i).q'))
        (h:=fun i => charge (c i)) (fun i => opposite (c i).q (c i).q')
    change total xs (fun i => d (c i)) ≤ total xs (fun i => charge (c i)) at hc
    change 7 < 15*total xs (fun i => charge (c i)-av (P (c i)))
    rw [subSum xs (fun i => charge (c i)) (fun i => av (P (c i)))]
    grind

theorem signedChildren
    (dn : total xs (fun i => d (c i)) = 1)
    (profit : 15*total xs (fun i => av (P (c i))) < 8)
    (yn : total xs (fun i => norm (c i)) = 1)
    (yloss : 262143 ≤ 262144*total xs (fun i => av (Y (c i)))) :
    256*box xs xs (fun i j => detLoss (c i) (c j)) > 1 :=
  gain _ (actualInput xs c dn profit yn yloss)

#print axioms byRow
#print axioms byPairs
#print axioms gain
#print axioms alignedLoss
#print axioms signedChildren
end Metric
