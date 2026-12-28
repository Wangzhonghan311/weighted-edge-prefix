module

public import Proof.Radii

@[expose] public section

open Lean.Grind Std
set_option maxHeartbeats 1800000
namespace Cross
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
variable {A B E : Type}

def tot (xs : List A) (f : A → R) := xs.foldr (fun i t => f i + t) 0
@[simp] theorem nil (f : A → R) : tot [] f = 0 := rfl
@[simp] theorem cons (i : A) (xs : List A) (f : A → R) :
    tot (i::xs) f = f i + tot xs f := rfl
theorem mono (xs : List A) {f g : A → R} (h : ∀ x ∈ xs, f x ≤ g x) :
    tot xs f ≤ tot xs g := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    rw [cons,cons]; grind
theorem zero (xs : List A) {f : A → R} (h : ∀ x ∈ xs, f x = 0) :
    tot xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]; grind
theorem plus (xs : List A) (f g : A → R) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => simp; grind
  | cons a l ih => rw [cons,cons,cons,ih]; grind
theorem times (xs : List A) (c : R) (f : A → R) :
    tot xs (fun x => c * f x) = c * tot xs f := by
  induction xs with
  | nil => simp; grind
  | cons a l ih => rw [cons,cons,ih]; grind
theorem swap (xs : List A) (ys : List B) (f : A → B → R) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    rw [nil]; exact (zero ys (fun _ _ => rfl)).symm
  | cons a l ih =>
    rw [cons,ih]
    exact (plus ys (f a) (fun y => tot l (fun x => f x y))).symm

/-- One payment per atom, even if several rounds try the same slot. -/
theorem payOnce (xs : List E) (f : E → R) (c : R) (pc : 0 ≤ c)
    (nd : xs.Nodup) (lim : ∀ x ∈ xs, f x ≤ c)
    (uniq : ∀ x ∈ xs, ∀ y ∈ xs, f x ≠ 0 → f y ≠ 0 → x = y) :
    tot xs f ≤ c := by
  induction xs with
  | nil => exact pc
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    have incl : ∀ x ∈ l, x ∈ a::l := fun x h => List.mem_cons_of_mem _ h
    have here : a ∈ a::l := by simp
    rw [cons]
    by_cases h : f a = 0
    · have rest := ih nd.2 (fun x hx => lim x (incl x hx))
        (fun x hx y hy => uniq x (incl x hx) y (incl y hy))
      grind
    · have tail : tot l f = 0 := by
        apply zero
        intro x hx
        by_cases h' : f x = 0
        · exact h'
        · have e := uniq a here x (incl x hx) h h'
          exact False.elim (nd.1 (e ▸ hx))
      have := lim a here
      grind

/-- An atom is a subinterval of a row times a scale slot.  The same scale
slot may be reused at a disjoint position.  For a fixed late round the
geometry supplies one fine cell per active row, position and scale. -/
structure Ledger (E A R : Type) where
  early : E → Nat
  b : E → R
  debit : E → A → R
  budget : A → R
  read : A → Nat → R
  scale : A → R
  D : Nat → R
  K : Nat → R
  late : Nat

variable (p : Ledger E A R)
structure Valid (xs : List E) (as' : List A) (g : R) : Prop where
  nodup : xs.Nodup
  pos : ∀ a ∈ as', 0 < p.scale a
  free : ∀ a ∈ as', 0 ≤ p.budget a
  dpos : ∀ i, 0 ≤ p.D i
  big : ∀ i, 4*p.D i + 1024 ≤ p.K i
  limited : ∀ e ∈ xs, ∀ a ∈ as', p.debit e a ≤ p.budget a
  signature : ∀ e ∈ xs, ∀ a ∈ as', p.debit e a ≠ 0 →
    Check.Pattern p.D p.K (p.read a) (p.scale a) (p.early e) p.late
  cell : ∀ a ∈ as', ∀ e ∈ xs, ∀ f ∈ xs, p.debit e a ≠ 0 → p.debit f a ≠ 0 →
    p.early e = p.early f → e = f
  mesh : ∀ e ∈ xs, p.b e ≤ ((2:R)^115*g*g) * tot as' (p.debit e)

/-- Eq. (30), after finite subdivision.  No disjointness hypothesis
between different early rounds. The sum ranges over all early indices. -/
theorem allLabels (xs : List E) (as' : List A) (g W : R)
    (h : Valid p xs as' g) (gpos : 0 ≤ g)
    (size : tot as' p.budget ≤ 32*W*(128*g)) :
    tot xs p.b ≤ 2^127*g^3*W := by
  have budget : tot xs (fun e => tot as' (p.debit e)) ≤ tot as' p.budget := by
    rw [swap]
    apply mono
    intro a ha
    apply payOnce xs _ _ (h.free a ha) h.nodup (fun e he => h.limited e he a ha)
    intro e he f hf ne nf
    apply h.cell a ha e he f hf ne nf
    exact Check.uniqueIndex (h.pos a ha) h.dpos h.big
      (h.signature e he a ha ne) (h.signature f hf a ha nf)
  have hs := mono xs h.mesh
  rw [times] at hs
  have hpow : (0:R) ≤ 2^115 := by grind
  have hp := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hpow gpos) gpos
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left budget hp
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left size hp
  have id : (2:R)^115*g*g*(32*W*(128*g)) = 2^127*g^3*W := by grind
  grind
end Cross
