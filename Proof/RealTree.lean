module

public import Proof.Bridge
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Signing
namespace EdgePrefix.RealTree
set_option maxHeartbeats 900000
-- A parent at time t has t previous bits. Histories are stored newest first.
abbrev Hist (n : ℕ) := Σ t : Fin n, Fin t.val → Bool
abbrev Child (n : ℕ) := Hist n × Bool
abbrev Entry (m n : ℕ) := Child n × Fin m
abbrev Price (m n : ℕ) := Entry m n → ℝ
abbrev Box (m n : ℕ) := Price m n × (Hist n → ℝ)
variable {m n : ℕ}
def hist (l : List Bool) (h : l.length < n) : Hist n := ⟨⟨_,h⟩, l.get⟩
def previous (n : ℕ) : List Bool → Option (Child n)
  | [] => none
  | b :: bs => if h : bs.length < n then some (hist bs h,b) else none
def parent (h : Hist n) := previous n (List.ofFn h.2)
theorem parent_hist (l : List Bool) (hl : l.length < n) :
    parent (hist l hl) = previous n l := by
  simp [parent, hist, List.ofFn_get]

def bound : ℝ := 2^320
def kappa : ℝ := 15/8
def hi (m n : ℕ) : Box m n := (fun _ => bound,fun _ => kappa)
def admissible (m n : ℕ) := Set.Icc (-(hi m n)) (hi m n)

def readZ (z : Price m n) (p : Option (Child n)) (i : Fin m) : ℝ :=
  match p with
  | none => 0
  | some c => z (c,i)

def residual (v : Fin n → Edge m) (x : Box m n) : Price m n :=
  fun ⟨⟨h,b⟩,i⟩ => readZ x.1 (parent h) i +
    (x.2 h + sign b) * coord (v h.1) i - x.1 ((h,b),i)

theorem tree (v : Fin n → Edge m) (x : Box m n)
    (hx : x ∈ admissible m n) (eq : residual v x = 0) :
    Tree bound (word v) (fun _ => 0) := by
  have aux : ∀ (k : ℕ) (l : List Bool), l.length + k = n →
      Tree bound ((word v).drop l.length) (readZ x.1 (previous n l)) := by
    intro k
    induction k with
    | zero =>
      intro l hl
      have nil : (word v).drop l.length = [] := List.drop_eq_nil_of_le (by simp [word]; omega)
      rw [nil]
      apply Tree.leaf
      intro i
      cases previous n l with
      | none => simp [readZ,bound]
      | some c => exact ⟨hx.1.1 (c,i),hx.2.1 (c,i)⟩
    | succ k ih =>
      intro l hl
      have lt : l.length < n := by omega
      let h := hist l lt
      have drop : (word v).drop l.length =
          coord (v h.1) :: (word v).drop (l.length+1) := by
        rw [List.drop_eq_getElem_cons (by simp [word]; exact lt)]
        simp [word,h,hist]
      have next (b : Bool) :
          Tree bound ((word v).drop (l.length+1))
            (step (readZ x.1 (previous n l)) (coord (v h.1)) (x.2 h + sign b)) := by
        have a := ih (b::l) (by simp; omega)
        rw [List.length_cons,previous,dite_eq_left lt] at a
        have y : step (readZ x.1 (previous n l)) (coord (v h.1)) (x.2 h + sign b) =
            readZ x.1 (some (h,b)) := by
          funext i
          have key := congrFun eq ((h,b),i)
          change readZ x.1 (parent h) i + (x.2 h + sign b) * coord (v h.1) i - x.1 ((h,b),i) = 0 at key
          rw [show parent h = previous n l from parent_hist l lt] at key
          exact sub_eq_zero.mp key
        rw [y]; exact a
      have lo : -(15/8:ℝ) ≤ x.2 h := hx.1.2 h
      have up : x.2 h ≤ (15/8:ℝ) := hx.2.2 h
      rw [drop]
      refine Signing.Tree.node (s:=x.2 h) ?_ (by linarith) (by linarith) ?_ ?_
      · intro i
        cases previous n l with
        | none => simp [readZ,bound]
        | some c => exact ⟨hx.1.1 (c,i),hx.2.1 (c,i)⟩
      · simpa [sign] using next true
      · simpa [sign, sub_eq_add_neg] using next false
  exact aux n [] (by simp)
end EdgePrefix.RealTree
