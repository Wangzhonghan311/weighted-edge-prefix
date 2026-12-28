import Spec
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Section 2, Lemma 3. Finite atomic version of the entire marking
and two-child construction. No independence of marks is required. -/
noncomputable section
namespace StaticGeom
open Function
open scoped Classical
set_option maxHeartbeats 800000
variable {I M : Type} [Fintype M]
abbrev Point (I : Type) := I → ℝ
abbrev Test (I M : Type) := M → Point I → ℝ

def shift (i : I) (r : ℝ) (x : Point I) : Point I :=
  fun j => x j + if j = i then r else 0

theorem shift_cancel (i : I) (r : ℝ) (x : Point I) :
    shift i (-r) (shift i r x) = x := by
  funext j
  by_cases e : j = i <;> simp [shift,e]

def trans (i : I) (r : ℝ) : Point I ≃ Point I where
  toFun := shift i r
  invFun := shift i (-r)
  left_inv := shift_cancel i r
  right_inv := by intro x; simpa using shift_cancel i (-r) x

theorem commute (i j : I) (a b : ℝ) (x : Point I) :
    shift i a (shift j b x) = shift j b (shift i a x) := by
  funext k
  simp only [shift]
  ring

def Small (d : Test I M) := ∀ m, HasFiniteSupport (d m)
def vol (f : Test I M) := ∑ m, ∑ᶠ x, f m x
def pull (i : I) (r : ℝ) (d : Test I M) : Test I M :=
  fun m x => d m (shift i r x)

omit [Fintype M] in
theorem Small.pull' {d : Test I M} (hd : Small d) (i : I) (r : ℝ) :
    Small (pull i r d) :=
  fun m => HasFiniteSupport.comp_of_injective (trans i r).injective (hd m)

omit [Fintype M] in
theorem Small.mul {d : Test I M} (hd : Small d) (g : Test I M) :
    Small (fun m x => d m x * g m x) :=
  fun m => (hd m).mul_left (g m)

omit [Fintype M] in
theorem Small.diff {d e : Test I M} (hd : Small d) (he : Small e) :
    Small (fun m x => |d m x - e m x|) :=
  fun m => ((hd m).sub (he m)).comp (g := fun a => |a|) abs_zero

theorem vol_pull (i : I) (r : ℝ) (f : Test I M) :
    vol (pull i r f) = vol f :=
  Fintype.sum_congr _ _ fun m => finsum_comp_equiv (trans i r) (f := f m)

theorem vol_add {f g : Test I M} (hf : Small f) (hg : Small g) :
    vol (fun m x => f m x + g m x) = vol f + vol g := by
  unfold vol
  rw [← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun m => finsum_add_distrib (hf m) (hg m)

theorem vol_scale (a : ℝ) (f : Test I M) :
    vol (fun m x => a * f m x) = a * vol f := by
  unfold vol
  simp only [Finset.mul_sum, mul_finsum]

theorem vol_le {f g : Test I M} (hf : Small f) (hg : Small g)
    (h : ∀ m x, f m x ≤ g m x) : vol f ≤ vol g :=
  Finset.sum_le_sum fun m _ => finsum_le_finsum (hf m) (hg m) (h m)

theorem vol_split (f : Test I (Bool × M)) :
    vol f = vol (fun m => f (true,m)) + vol (fun m => f (false,m)) := by
  unfold vol
  rw [Fintype.sum_prod_type,Fintype.sum_bool]

structure Density (I M : Type) where
  w : Test I M
  fin : Small w
  nn : ∀ m x, 0 ≤ w m x

def avg (d : Density I M) (f : Test I M) :=
  vol fun m x => d.w m x * f m x

/-- A law carried by the positive atoms. Its tests may use all marks jointly. -/
structure Law (d : Density I M) where
  E : Test I M → ℝ
  one : E (fun _ _ => 1) = 1
  add : ∀ f g, E (fun m x => f m x + g m x) = E f + E g
  scale : ∀ (a : ℝ) f, E (fun m x => a * f m x) = a * E f
  mono : ∀ {f g}, (∀ m x, 0 < d.w m x → f m x ≤ g m x) → E f ≤ E g

variable {d : Density I M}

def canonical (d : Density I M) (h : vol d.w = 1) : Law d where
  E := avg d
  one := by simpa [avg] using h
  add f g := by
    simp only [avg,mul_add]
    exact vol_add (d.fin.mul f) (d.fin.mul g)
  scale a f := by
    unfold avg
    rw [← vol_scale]
    congr 1
    funext m x
    ring
  mono := by
    intro f g hfg
    apply vol_le (d.fin.mul f) (d.fin.mul g)
    intro m x
    rcases (d.nn m x).eq_or_lt with h0 | hp
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hfg m x hp) hp.le

omit [Fintype M] in
theorem Law.const (L : Law d) (r : ℝ) : L.E (fun _ _ => r) = r := by
  simpa [L.one] using L.scale r (fun _ _ => 1)

def mean (L : Law d) : Point I := fun i => L.E (fun _ x => x i)
def Joint (L : Law d) : Prop :=
  ∀ f : M → ℝ, L.E (fun m _ => f m) = avg d (fun m _ => f m)

def variation (d : Density I M) (i : I) :=
  vol (fun m x => |d.w m (shift i (5/2) x) - d.w m (shift i (-(5/2)) x)|) / 2

def mark (d : Density I M) (i : I) : Density I (Bool × M) where
  w := fun bm x =>
    (if bm.1 then min else max)
      (d.w bm.2 (shift i (5/2) x)) (d.w bm.2 (shift i (-(5/2)) x)) * (1/2)
  fin := by
    rintro ⟨b,m⟩
    have a := d.fin.pull' i (5/2) m
    have c := d.fin.pull' i (-(5/2)) m
    cases b
    · exact (a.max c).mul_left (fun _ => 1/2)
    · exact (a.min c).mul_left (fun _ => 1/2)
  nn := by
    rintro ⟨b,m⟩ x
    apply mul_nonneg _ (by norm_num)
    cases b
    · exact le_max_of_le_left (d.nn m _)
    · exact le_min (d.nn m _) (d.nn m _)


theorem avg_add (d : Density I M) (f g : Test I M) :
    avg d (fun m x => f m x + g m x) = avg d f + avg d g := by
  simp only [avg,mul_add]
  exact vol_add (d.fin.mul f) (d.fin.mul g)

theorem avg_one (d : Density I M) : avg d (fun _ _ => 1) = vol d.w := by
  simp [avg]

theorem avg_pull (d : Density I M) (i : I) (r : ℝ) (f : Test I M) :
    vol (fun m x => pull i r d.w m x * f m x) =
      avg d (fun m x => f m (shift i (-r) x)) := by
  unfold avg
  rw [← vol_pull i r (fun m x => d.w m x * f m (shift i (-r) x))]
  congr 1
  funext m x
  simp only [pull,shift_cancel]

/-- Forgetting the latest bit is exactly a symmetric random translation. -/
theorem forget (d : Density I M) (i : I) (f : Test I M) :
    avg (mark d i) (fun bm x => f bm.2 x) =
    (1/2) * avg d (fun m x => f m (shift i (-(5/2)) x) + f m (shift i (5/2) x)) := by
  rw [avg_add]
  have hm := avg_pull d i (-(5/2)) f
  rw [neg_neg] at hm
  rw [← hm, ← avg_pull d i (5/2) f]
  unfold avg
  rw [vol_split, ← vol_add (f := fun m x => (mark d i).w (true,m) x * f m x)
    (g := fun m x => (mark d i).w (false,m) x * f m x)
    (fun m => ((mark d i).fin (true,m)).mul_left (f m))
    (fun m => ((mark d i).fin (false,m)).mul_left (f m)),
    ← vol_add ((d.fin.pull' i (5/2)).mul f) ((d.fin.pull' i (-(5/2))).mul f),
    ← vol_scale]
  congr 1
  funext m x
  simp only [mark,pull,ite_true,Bool.false_eq_true,ite_false]
  rw [← add_mul, ← add_mul, add_comm (min _ _) (max _ _),max_add_min]
  ring

theorem old_joint (d : Density I M) (i : I) (f : M → ℝ) :
    avg (mark d i) (fun bm _ => f bm.2) = avg d (fun m _ => f m) := by
  rw [forget d i (fun m _ => f m), avg_add]
  ring

theorem mass_mark (d : Density I M) (i : I) : vol (mark d i).w = vol d.w := by
  simpa only [avg_one] using old_joint d i (fun _ => 1)

theorem mean_mark (d : Density I M) (i j : I) :
    avg (mark d i) (fun _ x => x j) = avg d (fun _ x => x j) := by
  rw [forget d i (fun _ x => x j)]
  have he : (fun (_ : M) (x : Point I) =>
      shift i (-(5/2)) x j + shift i (5/2) x j) =
      (fun _ x => x j + x j) := by
    funext m x
    by_cases e : j = i <;> simp only [shift,e,ite_true,ite_false] <;> ring
  rw [he,avg_add]
  ring

def flag (bm : Bool × M) : ℝ := if bm.1 then 1 else 0
def prob (d : Density I M) (i : I) := avg (mark d i) (fun bm _ => flag bm)

theorem prob_eq (d : Density I M) (i : I) :
    prob d i = (vol d.w - variation d i) / 2 := by
  let a := fun m => (mark d i).w (true,m)
  let b := fun m => (mark d i).w (false,m)
  let t := fun m x => |pull i (5/2) d.w m x - pull i (-(5/2)) d.w m x|
  have fa : Small a := fun m => (mark d i).fin (true,m)
  have ft : Small t := (d.fin.pull' i _).diff (d.fin.pull' i _)
  have pp : prob d i = vol a := by
    unfold prob avg
    rw [vol_split]
    simp [flag,vol,a]
  have mm : vol d.w = vol a + vol b := (mass_mark d i).symm.trans (vol_split _)
  have bb : vol b = vol a + (1/2)*vol t := by
    rw [← vol_scale, ← vol_add (g := fun m x => (1/2)*t m x) fa (fun m => HasFiniteSupport.mul_right (fun _ => 1/2) (ft m))]
    congr 1
    funext m x
    simp only [a,b,t,mark,pull,ite_true,Bool.false_eq_true,ite_false]
    have h := max_sub_min_eq_abs (d.w m (shift i (5/2) x)) (d.w m (shift i (-(5/2)) x))
    rw [abs_sub_comm] at h
    linarith
  change prob d i = (vol d.w - vol t / 2) / 2
  linarith


theorem sort_contract (a b c e : ℝ) :
    |min a b - min c e| + |max a b - max c e| ≤ |a-c| + |b-e| := by
  have u := le_abs_self (a-c)
  have v := neg_le_abs (a-c)
  have w := le_abs_self (b-e)
  have z := neg_le_abs (b-e)
  rcases le_total a b with h|h <;> rcases le_total c e with k|k
  · rw [min_eq_left h, max_eq_right h, min_eq_left k, max_eq_right k]
  · rw [min_eq_left h, max_eq_right h, min_eq_right k, max_eq_left k]
    rcases le_total 0 (a-e) with p|p <;> rcases le_total 0 (b-c) with q|q <;>
      (first | rw [abs_of_nonneg p] | rw [abs_of_nonpos p]) <;>
      (first | rw [abs_of_nonneg q] | rw [abs_of_nonpos q]) <;> linarith
  · rw [min_eq_right h, max_eq_left h, min_eq_left k, max_eq_right k]
    rcases le_total 0 (a-e) with p|p <;> rcases le_total 0 (b-c) with q|q <;>
      (first | rw [abs_of_nonneg p] | rw [abs_of_nonpos p]) <;>
      (first | rw [abs_of_nonneg q] | rw [abs_of_nonpos q]) <;> linarith
  · rw [min_eq_right h, max_eq_left h, min_eq_right k, max_eq_left k, add_comm]

def gap (d : Density I M) (j : I) : Test I M :=
  fun m x => |pull j (5/2) d.w m x - pull j (-(5/2)) d.w m x|

omit [Fintype M] in
theorem gap_small (d : Density I M) (j : I) : Small (gap d j) :=
  (d.fin.pull' j _).diff (d.fin.pull' j _)

omit [Fintype M] in
theorem gap_bound (d : Density I M) (i j : I) (m : M) (x : Point I) :
    gap (mark d i) j (true,m) x + gap (mark d i) j (false,m) x ≤
      (1/2) * (pull i (5/2) (gap d j) m x + pull i (-(5/2)) (gap d j) m x) := by
  simp only [gap,pull,mark,ite_true,Bool.false_eq_true,ite_false,← sub_mul,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)]
  rw [commute i j (5/2) (5/2),commute i j (5/2) (-(5/2)),
      commute i j (-(5/2)) (5/2),commute i j (-(5/2)) (-(5/2)),← add_mul,mul_comm (1/2 : ℝ)]
  exact mul_le_mul_of_nonneg_right (sort_contract _ _ _ _) (by norm_num)

/-- Even after recording the whole old string the translation bound persists. -/
theorem variation_mark (d : Density I M) (i j : I) :
    variation (mark d i) j ≤ variation d j := by
  change vol (gap (mark d i) j) / 2 ≤ vol (gap d j) / 2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have a : Small (fun m => gap (mark d i) j (true,m)) :=
    fun m => gap_small _ _ _
  have b : Small (fun m => gap (mark d i) j (false,m)) :=
    fun m => gap_small _ _ _
  have c := (gap_small d j).pull' i (5/2)
  have e := (gap_small d j).pull' i (-(5/2))
  rw [vol_split, ← vol_add a b]
  refine le_trans (vol_le ?_ ?_ (gap_bound d i j)) ?_
  · exact fun m => (a m).add (b m)
  · exact fun m => HasFiniteSupport.mul_right (fun _ => 1/2) ((c m).add (e m))
  rw [vol_scale,vol_add c e,vol_pull,vol_pull]
  exact le_of_eq (by ring)


/-- Mark zero uses this same deterministic tie rule in both children. -/
def back (d : Density I M) (i : I) (m : M) (x : Point I) : ℝ :=
  if 0 < d.w m (shift i (5/2) x) then 5/2 else -(5/2)

omit [Fintype M] in
theorem back_ok (d : Density I M) (i : I) (m : M) (x : Point I)
    (h : 0 < (mark d i).w (false,m) x) :
    0 < d.w m (shift i (back d i m x) x) := by
  simp only [mark,Bool.false_eq_true,ite_false] at h
  unfold back
  split
  · assumption
  · rename_i hneg
    rcases lt_max_iff.mp (show 0 < max (d.w m (shift i (5/2) x))
        (d.w m (shift i (-(5/2)) x)) by linarith) with u|u
    · exact (hneg u).elim
    · exact u

omit [Fintype M] in
theorem both_ok (d : Density I M) (i : I) (m : M) (x : Point I)
    (h : 0 < (mark d i).w (true,m) x) :
    0 < d.w m (shift i (5/2) x) ∧ 0 < d.w m (shift i (-(5/2)) x) := by
  simp only [mark,ite_true] at h
  apply lt_min_iff.mp
  linarith

def bias (p s : ℝ) : ℝ := 1/2 + s / (5*p)

theorem bias_bounds {p s : ℝ} (hp : 2/5 ≤ p) (hs : |s| ≤ 1) :
    0 ≤ bias p s ∧ bias p s ≤ 1 := by
  have a : 0 < 5*p := by linarith
  obtain ⟨l,u⟩ := abs_le.mp hs
  have b : -(1/2) ≤ s / (5*p) := (le_div_iff₀ a).mpr (by linarith)
  have c : s / (5*p) ≤ 1/2 := (div_le_iff₀ a).mpr (by linarith)
  unfold bias
  constructor <;> linarith

def kernel (d : Density I M) (i : I) (s : ℝ) (f : Test I M) : Test I (Bool × M) :=
  fun bm x => if bm.1 then
    bias (prob d i) s * f bm.2 (shift i (5/2) x) +
    (1 - bias (prob d i) s) * f bm.2 (shift i (-(5/2)) x)
  else f bm.2 (shift i (back d i bm.2 x) x)

variable {i : I}

theorem kernel_old (d : Density I M) (i : I) (s : ℝ) (f : M → ℝ) :
    kernel d i s (fun m _ => f m) = fun bm _ => f bm.2 := by
  funext bm x
  unfold kernel
  split <;> ring

/-- Push a carried law back onto the positive set of the previous stage. -/
def child (L : Law (mark d i)) (hp : 2/5 ≤ prob d i) (s : ℝ) (hs : |s| ≤ 1) :
    Law d where
  E f := L.E (kernel d i s f)
  one := by rw [kernel_old d i s (fun _ => 1),L.one]
  add f g := by
    rw [← L.add]
    congr 1
    funext bm x
    unfold kernel
    split <;> ring
  scale a f := by
    rw [← L.scale]
    congr 1
    funext bm x
    unfold kernel
    split <;> ring
  mono := by
    intro f g h
    apply L.mono
    rintro ⟨b,m⟩ x hx
    cases b
    · exact h _ _ (back_ok _ _ _ _ hx)
    · have a := both_ok _ _ _ _ hx
      have b := bias_bounds hp hs
      exact add_le_add (mul_le_mul_of_nonneg_left (h _ _ a.1) b.1)
        (mul_le_mul_of_nonneg_left (h _ _ a.2) (sub_nonneg.mpr b.2))

/-- Each child separately recovers the *joint* law on all remaining bits. -/
theorem joint_child (L : Law (mark d i)) (hj : Joint L) (hp : 2/5 ≤ prob d i)
    (s : ℝ) (hs : |s| ≤ 1) : Joint (child L hp s hs) := by
  intro f
  change L.E (kernel d i s (fun m _ => f m)) = _
  rw [kernel_old,hj (fun bm => f bm.2),old_joint]

def delta (d : Density I M) (i : I) : Test I (Bool × M) :=
  fun bm x => if bm.1 then 0 else back d i bm.2 x

omit [Fintype M] in
theorem delta_bound (d : Density I M) (i : I) (bm : Bool × M) (x : Point I) :
    |delta d i bm x| ≤ (5/2) * (1 - flag bm) := by
  unfold delta back flag
  split
  · norm_num
  · split <;> norm_num

theorem flag_law (L : Law (mark d i)) (hj : Joint L) :
    L.E (fun bm _ => flag bm) = prob d i := hj flag

theorem offset_bound (L : Law (mark d i)) (hj : Joint L) (hp : 2/5 ≤ prob d i) :
    |L.E (delta d i)| ≤ 3/2 := by
  have h : ∀ (a : ℝ), L.E (fun bm _ => a * (1 - flag bm)) = a * (1 - prob d i) := by
    intro a
    have e : (fun (bm : Bool × M) (_ : Point I) => 1 - flag bm) =
        (fun bm _ => 1 + (-1)*flag bm) := by funext bm x; ring
    rw [L.scale,e,L.add,L.one,L.scale,flag_law L hj]
    ring
  have lo : L.E (fun bm _ => (-(5/2)) * (1 - flag bm)) ≤ L.E (delta d i) := by
    apply L.mono
    intro bm x _
    rw [neg_mul]
    exact (abs_le.mp (delta_bound d i bm x)).1
  have hi : L.E (delta d i) ≤ L.E (fun bm _ => (5/2) * (1 - flag bm)) :=
    L.mono fun bm x _ => (abs_le.mp (delta_bound d i bm x)).2
  rw [h] at lo hi
  rw [abs_le]
  constructor <;> linarith


theorem kernel_coord (d : Density I M) (i : I) (s : ℝ) (hp : 2/5 ≤ prob d i) :
    kernel d i s (fun _ x => x i) =
      fun bm x => (x i + delta d i bm x) + (s / prob d i) * flag bm := by
  have h0 : prob d i ≠ 0 := by linarith
  funext bm x
  simp only [kernel,shift,delta,flag,ite_true]
  split
  · unfold bias
    field_simp
    ring
  · ring

theorem kernel_other (d : Density I M) (i j : I) (h : j ≠ i) (s : ℝ) :
    kernel d i s (fun _ x => x j) = fun _ x => x j := by
  funext bm x
  simp only [kernel,shift,h,ite_false,add_zero]
  split <;> ring

theorem mean_child (L : Law (mark d i)) (hj : Joint L) (hp : 2/5 ≤ prob d i)
    (s : ℝ) (hs : |s| ≤ 1) :
    mean (child L hp s hs) = shift i (L.E (delta d i) + s) (mean L) := by
  funext j
  change L.E (kernel d i s (fun _ x => x j)) = _
  by_cases h : j = i
  · subst j
    rw [kernel_coord d i s hp,L.add,L.add,L.scale,flag_law L hj,
      div_mul_cancel₀ _ (show prob d i ≠ 0 by linarith)]
    simp only [shift,ite_true,mean,add_assoc]
  · rw [kernel_other d i j h]
    simp [shift,h,mean]

/-- No child law, offset, support choice or probability is supplied as input. -/
theorem two_children (L : Law (mark d i)) (hj : Joint L) (h1 : vol d.w = 1)
    (hv : variation d i ≤ 1/5) :
    ∃ (c : ℝ) (P N : Law d), |c| ≤ 3/2 ∧ Joint P ∧ Joint N ∧
      mean P = shift i (c+1) (mean L) ∧ mean N = shift i (c-1) (mean L) := by
  have hp : 2/5 ≤ prob d i := by rw [prob_eq,h1]; linarith
  have p : |(1:ℝ)| ≤ 1 := by norm_num
  have n : |(-1:ℝ)| ≤ 1 := by norm_num
  exact ⟨_,child L hp 1 p,child L hp (-1) n,offset_bound L hj hp,
    joint_child L hj hp _ p,joint_child L hj hp _ n,mean_child L hj hp _ p,
    by simpa only [sub_eq_add_neg] using mean_child L hj hp _ n⟩

#print axioms two_children


/-- The partial vector at a node contains all past choices. -/
inductive Tree (good : Point I → Prop) : List I → Point I → Prop
  | leaf {x} (h : good x) : Tree good [] x
  | node {x i l c} (hc : |c| ≤ 3/2)
      (pos : Tree good l (shift i (c+1) x))
      (neg : Tree good l (shift i (c-1) x)) : Tree good (i::l) x

/-- Reading the decision list from the end prepends a bit to the mark string.
The continuation consumes it in the opposite order at *each* history. -/
theorem grow (good : Point I → Prop) (l tail : List I)
    (d : Density I M) (mass : vol d.w = 1)
    (tv : ∀ i ∈ l, variation d i ≤ 1/5)
    (done : ∀ L : Law d, Joint L → Tree good tail (mean L)) :
    Tree good (l ++ tail) (fun j => avg d (fun _ x => x j)) := by
  induction l using List.reverseRecOn generalizing M tail with
  | nil => exact done (canonical d mass) (fun _ => rfl)
  | append_singleton l i ih =>
    have v : variation d i ≤ 1/5 := tv i (by simp)
    have w : ∀ j ∈ l, variation (mark d i) j ≤ 1/5 :=
      fun j h => (variation_mark d i j).trans (tv j (by simp [h]))
    have recstep : ∀ L : Law (mark d i), Joint L → Tree good (i::tail) (mean L) := by
      intro L hj
      obtain ⟨c,P,N,hc,p,n,hP,hN⟩ := two_children L hj mass v
      exact .node hc (hP ▸ done P p) (hN ▸ done N n)
    have t := ih (i::tail) (mark d i) ((mass_mark d i).trans mass) w recstep
    simpa only [List.append_assoc,List.singleton_append,mean_mark] using t

omit [Fintype M] in
theorem Law.sum (L : Law d) (s : Finset I) (f : I → Test I M) :
    L.E (fun m x => ∑ j ∈ s, f j m x) = ∑ j ∈ s, L.E (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [L.const]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha,L.add,ih]

variable {R : Type} [Fintype I]

def form (a : I → ℝ) (x : Point I) := ∑ j, a j * x j
def Within (A : R → I → ℝ) (B : ℝ) (x : Point I) : Prop :=
  ∀ r, |form (A r) x| ≤ B

omit [Fintype M] in
theorem within_mean (A : R → I → ℝ) (B : ℝ)
    (supp : ∀ m x, 0 < d.w m x → Within A B x)
    (L : Law d) : Within A B (mean L) := by
  intro r
  have e : form (A r) (mean L) = L.E (fun _ x => form (A r) x) := by
    unfold form mean
    rw [L.sum Finset.univ (fun j _ x => A r j * x j)]
    simp only [L.scale]
  rw [e,abs_le]
  constructor
  · calc
      -B = L.E (fun _ _ => -B) := (L.const _).symm
      _ ≤ _ := L.mono fun m x h => (abs_le.mp (supp m x h r)).1
  · calc
      _ ≤ L.E (fun _ _ => B) := L.mono fun m x h => (abs_le.mp (supp m x h r)).2
      _ = B := L.const _

/-- Discrete Lemma 3 from an arbitrary centered finite atomic law.
The column and row bounds are needed only to obtain the starting law. -/
theorem discrete_branch (A : R → I → ℝ) (B : ℝ) (l : List I)
    (d : Density I M) (mass : vol d.w = 1)
    (center : ∀ j, avg d (fun _ x => x j) = 0)
    (tv : ∀ i ∈ l, variation d i ≤ 1/5)
    (supp : ∀ m x, 0 < d.w m x → Within A B x) :
    Tree (Within A B) l (fun _ => 0) := by
  have t := grow (Within A B) l [] d mass tv
    (fun L _ => .leaf (within_mean A B supp L))
  simpa only [List.append_nil,center] using t

#print axioms variation_mark
#print axioms discrete_branch


def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The offset can use only signs strictly before this decision. -/
def Past {T : Type} [LT T] (t : T) (b b' : T → Bool) : Prop :=
  ∀ j, j < t → b j = b' j

section Paths
variable [LinearOrder I] {G : Point I → Prop} {l : List I} {x : Point I}

omit [Fintype I] in
theorem realize (tr : Tree G l x) (ord : l.Pairwise (· < ·)) :
    ∃ y : (I → Bool) → Point I, (∀ b, G (y b)) ∧
      (∀ b j, j ∉ l → y b j = x j) ∧
      ∀ i ∈ l, ∀ b, |y b i - x i - sign (b i)| ≤ 3/2 ∧
        ∀ b', Past i b b' → y b i - sign (b i) = y b' i - sign (b' i) := by
  induction tr with
  | leaf h => exact ⟨fun _ => _,fun _ => h,fun _ _ _ => rfl,by simp⟩
  | @node x i l c hc _ _ ihp ihn =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    have miss : i ∉ l := fun h => (lt_irrefl i) (first i h)
    obtain ⟨p,pg,pe,pc⟩ := ihp rest
    obtain ⟨n,ng,ne,nc⟩ := ihn rest
    let y := fun b : I → Bool => if b i then p b else n b
    have top (b : I → Bool) : y b i - sign (b i) = x i + c := by
      unfold y sign
      cases b i <;> simp only [Bool.false_eq_true,ite_false,ite_true,pe b i miss,
        ne b i miss,shift] <;> ring
    refine ⟨y,?_,?_,?_⟩
    · intro b
      unfold y
      split
      · exact pg b
      · exact ng b
    · intro b j h
      simp only [List.mem_cons,not_or] at h
      unfold y
      cases b i <;> simp [pe b j h.2,ne b j h.2,shift,h.1]
    · intro j hj b
      rcases List.mem_cons.mp hj with rfl|hj
      · refine ⟨?_,fun b' _ => (top b).trans (top b').symm⟩
        rw [show y b j - x j - sign (b j) = c by linarith [top b]]
        exact hc
      · have hlt := first j hj
        have neq := ne_of_gt hlt
        constructor
        · unfold y
          split
          · simpa [shift,neq] using (pc j hj b).1
          · simpa [shift,neq] using (nc j hj b).1
        · intro b' hb
          unfold y
          rw [← hb i hlt]
          split
          · exact (pc j hj b).2 b' hb
          · exact (nc j hj b).2 b' hb

def Plan (G : Point I → Prop) (y : (I → Bool) → Point I) : Prop :=
  (∀ b, G (y b)) ∧
  (∀ i b, |y b i - sign (b i)| ≤ 3/2) ∧
  (∀ i b b', Past i b b' → y b i - sign (b i) = y b' i - sign (b' i))

omit [Fintype I] in
theorem plan_of_tree (tr : Tree G l (fun _ => 0)) (ord : l.Pairwise (· < ·))
    (all : ∀ i, i ∈ l) : ∃ y, Plan G y := by
  obtain ⟨y,h,_,k⟩ := realize tr ord
  exact ⟨y,h,fun i b => by simpa using (k i (all i) b).1,fun i b => (k i (all i) b).2⟩
end Paths

theorem leaf_vectors {k : ℕ} (A : R → Fin k → ℝ)
    (d : Density (Fin k) M) (mass : vol d.w = 1)
    (center : ∀ j, avg d (fun _ x => x j) = 0)
    (tv : ∀ i, variation d i ≤ 1/5)
    (supp : ∀ m x, 0 < d.w m x → Within A 1280 x) :
    ∃ y, Plan (Within A 1280) y :=
  plan_of_tree (discrete_branch A 1280 (List.finRange k) d mass center (fun i _ => tv i) supp)
    (List.pairwise_lt_finRange k) List.mem_finRange

#print axioms leaf_vectors


section Sampling
open Filter Topology

/-- Mesh 5/(2(n+1)), so both half-translations are exact lattice symmetries. -/
def mesh (n : ℕ) : ℝ := 5 / (2*((n:ℝ)+1))

def lattice (n : ℕ) (x : Point I) : Prop :=
  ∀ j, ∃ k : ℤ, 2 * ((n:ℝ)+1) * x j = 5 * (k:ℝ)

omit [Fintype I] in
theorem lattice_neg (n : ℕ) (x : Point I) : lattice n (-x) ↔ lattice n x := by
  have h : ∀ y : Point I, lattice n y → lattice n (-y) := by
    intro y hy j
    obtain ⟨k,e⟩ := hy j
    refine ⟨-k,?_⟩
    simp only [Pi.neg_apply,Int.cast_neg,mul_neg,e]
  exact ⟨fun t => by simpa using h _ t,h _⟩

omit [Fintype I] in
theorem on_shift {n : ℕ} {x : Point I} (h : lattice n x) (i : I)
    (r : ℝ) (hr : r = 5/2 ∨ r = -(5/2)) : lattice n (shift i r x) := by
  intro j
  obtain ⟨k,e⟩ := h j
  by_cases he : j = i
  · simp only [shift,he,ite_true] at e ⊢
    rcases hr with rfl|rfl
    · refine ⟨k + (n:ℤ) + 1,?_⟩
      simp only [Int.cast_add,Int.cast_natCast,Int.cast_one]
      linarith
    · refine ⟨k - (n:ℤ) - 1,?_⟩
      simp only [Int.cast_sub,Int.cast_natCast,Int.cast_one]
      linarith
  · exact ⟨k,by simpa [shift,he] using e⟩

omit [Fintype I] in
theorem lattice_shift (n : ℕ) (x : Point I) (i : I)
    (r : ℝ) (hr : r = 5/2 ∨ r = -(5/2)) :
    lattice n (shift i r x) ↔ lattice n x := by
  constructor
  · intro h
    have t := on_shift h i (-r) (by rcases hr with rfl|rfl <;> simp)
    rwa [shift_cancel] at t
  · exact fun h => on_shift h i r hr

def sample (q : Point I → ℝ) (n : ℕ) (x : Point I) : ℝ :=
  if lattice n x then mesh n ^ Fintype.card I * q x else 0

def riemann (q : Point I → ℝ) (n : ℕ) := ∑ᶠ x, sample q n x

def diffQ (q : Point I → ℝ) (i : I) (x : Point I) :=
  |q (shift i (5/2) x) - q (shift i (-(5/2)) x)|

theorem mesh_pos (n : ℕ) : 0 < mesh n :=
  div_pos (by norm_num) (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
    (Nat.cast_nonneg n) (by norm_num)))

theorem sample_diff (q : Point I → ℝ) (n : ℕ) (i : I) (x : Point I) :
    |sample q n (shift i (5/2) x) - sample q n (shift i (-(5/2)) x)| =
    sample (diffQ q i) n x := by
  unfold sample diffQ
  rw [lattice_shift _ _ _ _ (.inl rfl),lattice_shift _ _ _ _ (.inr rfl)]
  split
  · rw [← mul_sub, abs_mul, abs_of_pos (pow_pos (mesh_pos n) _)]
  · simp

variable {q : Point I → ℝ} {n : ℕ}

def atomize (hn : 0 < riemann q n) (hq : ∀ x, 0 ≤ q x) : Density I Unit where
  w := fun _ x => (riemann q n)⁻¹ * sample q n x
  fin := by
    intro _
    have h : HasFiniteSupport (sample q n) := hasFiniteSupport_of_finsum_ne_zero hn.ne'
    exact HasFiniteSupport.mul_right (fun _ => (riemann q n)⁻¹) h
  nn := by
    intro _ x
    apply mul_nonneg (inv_pos.mpr hn).le
    unfold sample
    split
    · exact mul_nonneg (pow_pos (mesh_pos n) _).le (hq _)
    · exact le_rfl

theorem atom_mass (hn : 0 < riemann q n) (hq : ∀ x, 0 ≤ q x) :
    vol (atomize hn hq).w = 1 := by
  rw [vol,Fintype.sum_unique]
  change (∑ᶠ x, (riemann q n)⁻¹ * sample q n x) = 1
  rw [← mul_finsum]
  exact inv_mul_cancel₀ hn.ne'

theorem atom_center (hn : 0 < riemann q n) (hq : ∀ x, 0 ≤ q x)
    (even : ∀ x, q (-x) = q x) (j : I) :
    avg (atomize hn hq) (fun _ x => x j) = 0 := by
  rw [avg,vol,Fintype.sum_unique]
  let f := fun x => (atomize hn hq).w () x * x j
  have e : ∀ x, f ((Equiv.neg (Point I)) x) = - f x := by
    intro x
    by_cases e : lattice n x <;> simp [f,atomize,sample,lattice_neg,even,e]
  have a := finsum_comp_equiv (Equiv.neg (Point I)) (f := f)
  rw [finsum_congr e,finsum_neg_distrib] at a
  change (∑ᶠ x, f x) = 0
  linarith

theorem atom_tv (hn : 0 < riemann q n) (hq : ∀ x, 0 ≤ q x) (i : I) :
    variation (atomize hn hq) i = (riemann q n)⁻¹ * riemann (diffQ q i) n / 2 := by
  rw [variation,vol,Fintype.sum_unique]
  change (∑ᶠ x, |(riemann q n)⁻¹ * sample q n (shift i (5/2) x) -
    (riemann q n)⁻¹ * sample q n (shift i (-(5/2)) x)|) / 2 = _
  simp only [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hn),sample_diff,← mul_finsum]
  rfl

theorem atom_support (hn : 0 < riemann q n) (hq : ∀ x, 0 ≤ q x)
    (m : Unit) (x : Point I) (hx : 0 < (atomize hn hq).w m x) : 0 < q x := by
  rcases (hq x).eq_or_lt with h|h
  · simp [atomize,sample,← h] at hx
  · exact h


/-- Scalar integral inputs only. Mass need not be normalized. -/
def TranslationEstimates (q : Point I → ℝ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ Tendsto (riemann q) atTop (𝓝 Z) ∧
    ∀ i : I, ∃ D : ℝ, D < (2/5)*Z ∧ Tendsto (riemann (diffQ q i)) atTop (𝓝 D)

theorem mesh_exists (h : TranslationEstimates q) :
    ∃ n, 0 < riemann q n ∧ ∀ i, riemann (diffQ q i) n < (2/5) * riemann q n := by
  obtain ⟨Z,hZ,lim,hD⟩ := h
  have hpos : ∀ᶠ n in atTop, 0 < riemann q n := lim.eventually_const_lt hZ
  have ht : ∀ᶠ n in atTop, ∀ i, riemann (diffQ q i) n < (2/5) * riemann q n := by
    rw [eventually_all]
    intro i
    obtain ⟨D,h,ld⟩ := hD i
    exact ld.eventually_lt (lim.const_mul (2/5)) h
  exact (hpos.and ht).exists

theorem branch_from_density {k : ℕ} (A : R → Fin k → ℝ) (q : Point (Fin k) → ℝ)
    (hq : ∀ x, 0 ≤ q x) (even : ∀ x, q (-x) = q x)
    (supp : ∀ x, 0 < q x → Within A 1280 x)
    (h : TranslationEstimates q) : ∃ y, Plan (Within A 1280) y := by
  obtain ⟨n,hn,ht⟩ := mesh_exists h
  apply leaf_vectors A (atomize hn hq) (atom_mass hn hq) (atom_center hn hq even)
  · intro i
    rw [atom_tv,inv_mul_eq_div]
    have a := (div_lt_iff₀ hn).mpr (ht i)
    linarith
  · exact fun m x hx => supp x (atom_support hn hq m x hx)

end Sampling
#print axioms branch_from_density


section Truncation
variable [Fintype R]

def psi (v : ℝ) := (max (1 - (max (|v|-1) 0)^3) 0)^4

theorem psi_vanish {v : ℝ} (h : 2 ≤ |v|) : psi v = 0 := by
  have h1 : 1 ≤ max (|v|-1) 0 := le_max_of_le_left (by linarith)
  have h2 : 1 ≤ (max (|v|-1) 0)^3 := one_le_pow₀ h1
  unfold psi
  rw [max_eq_right (sub_nonpos.mpr h2)]
  norm_num

theorem psi_nn (v : ℝ) : 0 ≤ psi v := pow_nonneg (le_max_right _ _) _

/-- Insert exp as F for the unnormalised Gaussian, in scaled coordinates x=160z.
Constant density factors cancel in the normalization of the sampled atoms. -/
def smooth (A : R → I → ℝ) (F : ℝ → ℝ) (x : Point I) : ℝ :=
  F (-(∑ j, (x j / 160)^2) / 2) * ∏ r, psi (form (A r) x / 640)

theorem smooth_even (A : R → I → ℝ) (F : ℝ → ℝ) (x : Point I) :
    smooth A F (-x) = smooth A F x := by
  simp only [smooth, form, psi, Pi.neg_apply,neg_div,neg_sq,mul_neg,
    Finset.sum_neg_distrib,abs_neg]

theorem smooth_nn (A : R → I → ℝ) {F : ℝ → ℝ} (hf : ∀ v, 0 ≤ F v) (x : Point I) :
    0 ≤ smooth A F x := mul_nonneg (hf _) (Finset.prod_nonneg (fun _ _ => psi_nn _))

theorem smooth_support (A : R → I → ℝ) (F : ℝ → ℝ) (x : Point I)
    (hx : 0 < smooth A F x) : Within A 1280 x := by
  intro r
  by_contra! h
  have e : psi (form (A r) x / 640) = 0 := by
    apply psi_vanish
    rw [abs_div,abs_of_pos (show (0:ℝ) < 640 by norm_num)]
    linarith
  have z := Finset.prod_eq_zero (f := fun a => psi (form (A a) x / 640))
    (Finset.mem_univ r) e
  simp [smooth,z] at hx

structure Admissible (A : R → I → ℝ) : Prop where
  coord : ∀ j, ∃ r, ∀ x, form (A r) x = x j
  rows : ∀ r, ∑ j, (A r j)^2 ≤ 1
  cols : ∀ j, ∑ r, (A r j)^2 ≤ 3

/-- The remaining analytic obligation is deliberately separated from branching. -/
theorem smooth_branch {k : ℕ} (A : R → Fin k → ℝ) (F : ℝ → ℝ) (hf : ∀ v, 0 ≤ F v)
    (h : TranslationEstimates (smooth A F)) : ∃ y, Plan (Within A 1280) y :=
  branch_from_density A _ (smooth_nn A hf) (smooth_even A F) (smooth_support A F) h

theorem branch_reduction {k : ℕ} (F : ℝ → ℝ) (hf : ∀ v, 0 ≤ F v)
    (analytic : ∀ A : R → Fin k → ℝ, Admissible A → TranslationEstimates (smooth A F)) :
    ∀ A : R → Fin k → ℝ, Admissible A → ∃ y, Plan (Within A 1280) y :=
  fun A hA => smooth_branch A F hf (analytic A hA)

#print axioms branch_reduction
end Truncation


section Terminal
variable {k n : ℕ} {E : Type}
abbrev MatrixU (n k : ℕ) := Fin n → Fin k → ℝ

/-- g enumerates the good depths, in their original order. -/
def correction (g : Fin k → Fin n) (U : MatrixU n k) (t : Fin n) (j : Fin k) :=
  U t j - if g j = t then 1 else 0

def denom (g : Fin k → Fin n) (t : Fin n) : ℝ :=
  if ∃ j, g j = t then 1/5120 else 2

def composed (w : Fin n → ℝ) (U : MatrixU n k) (j : Fin k) :=
  ∑ t, w t * U t j

/-- Exact test rows of Lemma 4. A zero residual has a zero row. -/
def tests (g : Fin k → Fin n) (U : MatrixU n k)
    (w : E → Fin n → ℝ) (N : E → ℝ) :
    (Fin k ⊕ Fin n ⊕ E) → Fin k → ℝ
  | .inl i => fun j => if j = i then 1 else 0
  | .inr (.inl t) => fun j => correction g U t j / denom g t
  | .inr (.inr e) => fun j => composed (w e) U j / (2*N e)

def out (g : Fin k → Fin n) (U : MatrixU n k) (y : (Fin k → Bool) → Point (Fin k))
    (b : Fin n → Bool) (t : Fin n) := form (U t) (y (b ∘ g))

theorem form_div (v : Fin k → ℝ) (s : ℝ) (x : Point (Fin k)) :
    form (fun j => v j / s) x = form v x / s := by
  unfold form
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Fintype.sum_congr _ _ fun _ => by ring

theorem form_comp (w : Fin n → ℝ) (U : MatrixU n k) (x : Point (Fin k)) :
    form w (fun t => form (U t) x) = form (composed w U) x := by
  simp only [form,composed,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

variable {g : Fin k → Fin n} {U : MatrixU n k} {w : E → Fin n → ℝ}
  {N : E → ℝ} {y : (Fin k → Bool) → Point (Fin k)}

theorem correction_good (hg : StrictMono g) (i : Fin k) (x : Point (Fin k)) :
    form (U (g i)) x = form (correction g U (g i)) x + x i := by
  simp only [form,correction,hg.injective.eq_iff,sub_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_sub_distrib,Fintype.sum_ite_eq',sub_add_cancel]

theorem correction_bad (t : Fin n) (h : ¬ ∃ i, g i = t) :
    correction g U t = U t := by
  funext j
  simp [correction,show g j ≠ t from fun e => h ⟨j,e⟩]

theorem correction_bound (plan : Plan (Within (tests g U w N) 1280) y)
    (b : Fin n → Bool) (t : Fin n) :
    |form (correction g U t) (y (b ∘ g))| ≤ 1280 * denom g t := by
  have a := plan.1 (b ∘ g) (.inr (.inl t))
  change |form (fun j => correction g U t j / denom g t) (y (b ∘ g))| ≤ 1280 at a
  have pos : 0 < denom g t := by unfold denom; split <;> norm_num
  rw [form_div,abs_div,abs_of_pos pos] at a
  exact (div_le_iff₀ pos).mp a

theorem correction_past (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (plan : Plan (Within (tests g U w N) 1280) y)
    {t : Fin n} {b b' : Fin n → Bool} (same : Past t b b') :
    form (correction g U t) (y (b ∘ g)) = form (correction g U t) (y (b' ∘ g)) := by
  apply Fintype.sum_congr
  intro j
  rcases lt_or_ge (g j) t with h|h
  · have hj : Past j (b ∘ g) (b' ∘ g) := fun a ha => same _ ((hg ha).trans h)
    have eq := plan.2.2 j _ _ hj
    simp only [Function.comp_apply,same (g j) h,sub_left_inj] at eq
    rw [eq]
  · simp [tri t j h]

theorem out_good (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (plan : Plan (Within (tests g U w N) 1280) y)
    (i : Fin k) (b : Fin n → Bool) :
    |out g U y b (g i) - sign (b (g i))| ≤ 7/4 ∧
      ∀ b', Past (g i) b b' →
      out g U y b (g i) - sign (b (g i)) = out g U y b' (g i) - sign (b' (g i)) := by
  have a := correction_bound plan b (g i)
  rw [denom,ite_eq_left (show ∃ j, g j = g i from ⟨i,rfl⟩)] at a
  have c := plan.2.1 i (b ∘ g)
  simp only [Function.comp_apply] at c
  unfold out
  rw [correction_good hg,add_sub_assoc]
  constructor
  · exact (abs_add_le _ _).trans (by linarith)
  · intro b' h
    have hj : Past i (b ∘ g) (b' ∘ g) := fun j hj => h _ (hg hj)
    have eq := plan.2.2 i _ _ hj
    simp only [Function.comp_apply] at eq
    rw [correction_good (U:=U) hg,add_sub_assoc,eq,correction_past hg tri plan h]


theorem out_bound (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (plan : Plan (Within (tests g U w N) 1280) y)
    (b : Fin n → Bool) (t : Fin n) : |out g U y b t| ≤ 2560 := by
  by_cases good : ∃ i, g i = t
  · obtain ⟨i,rfl⟩ := good
    have a := abs_le.mp (out_good hg tri plan i b).1
    rw [abs_le]
    unfold sign at a
    split at a <;> constructor <;> linarith
  · have a := correction_bound plan b t
    rw [correction_bad t good,denom,ite_eq_right_iff.mpr (fun e => (good e).elim)] at a
    unfold out
    linarith

theorem out_causal (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (plan : Plan (Within (tests g U w N) 1280) y)
    (t : Fin n) (b b' : Fin n → Bool) (h : ∀ j, j ≤ t → b j = b' j) :
    out g U y b t = out g U y b' t := by
  have past : Past t b b' := fun j hj => h j hj.le
  by_cases good : ∃ i, g i = t
  · obtain ⟨i,rfl⟩ := good
    have a := (out_good hg tri plan i b).2 b' past
    rwa [h (g i) le_rfl,sub_left_inj] at a
  · have a := correction_past hg tri plan past
    rw [correction_bad t good] at a
    exact a

theorem out_residual (plan : Plan (Within (tests g U w N) 1280) y)
    (size : ∀ e, 0 ≤ N e) (zero : ∀ e, N e = 0 → ∀ t, w e t = 0)
    (e : E) (b : Fin n → Bool) : |form (w e) (out g U y b)| ≤ 2560 * N e := by
  rcases (size e).eq_or_lt with he | he
  · simp [form,zero e he.symm,← he]
  have a := plan.1 (b ∘ g) (.inr (.inr e))
  change |form (fun j => composed (w e) U j / (2*N e)) (y (b ∘ g))| ≤ 1280 at a
  have hp : 0 < 2 * N e := mul_pos zero_lt_two he
  rw [form_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at a
  unfold out
  rw [form_comp]
  linarith

theorem out_cancel (C : E → Fin n → ℝ) (cu : ∀ e j, composed (C e) U j = 0)
    (e : E) (b : Fin n → Bool) : form (C e) (out g U y b) = 0 := by
  unfold out
  rw [form_comp]
  simp [form,cu]

/-- What is used when pairing prices with the constructed leaves. -/
structure Payoff (g : Fin k → Fin n) (C w : E → Fin n → ℝ) (N : E → ℝ)
    (u : (Fin n → Bool) → Point (Fin n)) : Prop where
  bounded : ∀ b t, |u b t| ≤ 2560
  causal : ∀ t b b', (∀ j, j ≤ t → b j = b' j) → u b t = u b' t
  good : ∀ i b, |u b (g i) - sign (b (g i))| ≤ 7/4 ∧
      ∀ b', Past (g i) b b' →
        u b (g i) - sign (b (g i)) = u b' (g i) - sign (b' (g i))
  cancel : ∀ e b, form (C e) (u b) = 0
  residual : ∀ e b, |form (w e) (u b)| ≤ 2560 * N e

theorem payoff_of_plan (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (C : E → Fin n → ℝ) (cu : ∀ e j, composed (C e) U j = 0)
    (size : ∀ e, 0 ≤ N e) (zero : ∀ e, N e = 0 → ∀ t, w e t = 0)
    (plan : Plan (Within (tests g U w N) 1280) y) :
    Payoff g C w N (out g U y) :=
  ⟨out_bound hg tri plan,out_causal hg tri plan,out_good hg tri plan,
   out_cancel C cu,out_residual plan size zero⟩

theorem payoff_from_density [Fintype E] (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (C : E → Fin n → ℝ) (cu : ∀ e j, composed (C e) U j = 0)
    (size : ∀ e, 0 ≤ N e) (zero : ∀ e, N e = 0 → ∀ t, w e t = 0)
    (F : ℝ → ℝ) (hf : ∀ v, 0 ≤ F v)
    (analytic : TranslationEstimates (smooth (tests g U w N) F)) :
    ∃ u, Payoff g C w N u := by
  obtain ⟨y,hy⟩ := smooth_branch _ F hf analytic
  exact ⟨_,payoff_of_plan hg tri C cu size zero hy⟩

#print axioms payoff_from_density


/-- Finite Bessel inequality with non-unit, possibly zero, orthogonal rows. -/
theorem bessel {J T : Type} [Fintype J] [Fintype T] (V : J → T → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (ortho : ∀ i j, i ≠ j → ∑ t, V i t * V j t = 0)
    (bound : ∀ i, ∑ t, (V i t)^2 ≤ K) (x : T → ℝ) :
    ∑ i, (∑ t, x t * V i t)^2 ≤ K * ∑ t, (x t)^2 := by
  let c := fun i => ∑ t, x t * V i t
  let z := fun t => ∑ i, c i * V i t
  let S := ∑ i, (c i)^2
  have swap (v : T → ℝ) : ∑ t, v t * z t = ∑ i, c i * ∑ t, v t * V i t := by
    simp only [z,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun t => by ring
  have sx : ∑ t, x t * z t = S := by
    rw [swap]
    simp only [S,c,pow_two]
  have sz : ∑ t, (z t)^2 ≤ K * S := by
    simp only [pow_two,swap z,S,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h : ∑ t, z t * V i t = c i * ∑ t, V i t ^ 2 := by
      rw [show (∑ t, z t * V i t) = ∑ t, V i t * z t by simp [mul_comm],swap,
        Fintype.sum_eq_single i]
      · simp only [pow_two]
      · intro j hne
        rw [ortho i j (Ne.symm hne),mul_zero]
    rw [← Finset.mul_sum,h]
    nlinarith only [mul_le_mul_of_nonneg_left (bound i) (sq_nonneg (c i))]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x z
  rw [sx] at cs
  have h := cs.trans (mul_le_mul_of_nonneg_left sz
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  change S ≤ _
  by_contra! e
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with hz|hp
  · have nn : 0 ≤ K * (∑ t, x t ^ 2) := mul_nonneg hK (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · nlinarith only [h,mul_lt_mul_of_pos_right e hp]


def sigma : ℝ := 1/5120
def cap : ℝ := 1 + sigma^2

theorem div_sq_sum {T : Type} [Fintype T] (f : T → ℝ) (c : ℝ) :
    ∑ j, (f j / c)^2 = (∑ j, f j^2) / c^2 := by
  simp only [div_pow]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem unit_sq (i : Fin k) :
    ∑ j : Fin k, (if j = i then (1:ℝ) else 0)^2 = 1 := by
  simp [ite_pow]

theorem U_rows
    (orth : ∀ i j, i ≠ j → ∑ t, U t i * U t j = 0)
    (cols : ∀ i, ∑ t, (U t i)^2 ≤ cap)
    (t : Fin n) : ∑ i, (U t i)^2 ≤ cap := by
  have h := bessel (fun i t => U t i) cap (by norm_num [cap,sigma]) orth cols
    (fun j => if j = t then 1 else 0)
  simpa [unit_sq,ite_mul] using h

theorem correction_sq_good (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (i : Fin k) :
    (∑ j, correction g U (g i) j ^ 2) + 1 = ∑ j, (U (g i) j)^2 := by
  have diag : U (g i) i = 1 := by simpa [correction,sub_eq_zero] using tri (g i) i le_rfl
  rw [← unit_sq i, ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro j
  by_cases e : j = i
  · simp [e,diag,correction]
  · simp [correction,hg.injective.eq_iff,e]

theorem correction_sq_col (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (j : Fin k) :
    (∑ t, correction g U t j ^ 2) + 1 = ∑ t, (U t j)^2 := by
  have diag : U (g j) j = 1 := by simpa [correction,sub_eq_zero] using tri (g j) j le_rfl
  rw [← unit_sq (g j), ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro t
  by_cases e : t = g j
  · simp [e,diag,correction]
  · simp [correction,e,Ne.symm e]

theorem scaled_row (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (rows : ∀ t, ∑ i, (U t i)^2 ≤ cap)
    (t : Fin n) : ∑ j, (correction g U t j / denom g t)^2 ≤ 1 := by
  rw [div_sq_sum]
  by_cases b : ∃ i, g i = t
  · obtain ⟨i,rfl⟩ := b
    rw [denom,ite_eq_left (show ∃ j, g j = g i from ⟨i,rfl⟩)]
    have a := rows (g i)
    unfold cap sigma at a
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1/5120)^2)]
    linarith [correction_sq_good hg tri i]
  · have e : denom g t = 2 := by simp [denom,b]
    rw [correction_bad t b,e]
    have a := rows t
    unfold cap sigma at a
    linarith

theorem scaled_col (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (cols : ∀ i, ∑ t, (U t i)^2 ≤ cap)
    (j : Fin k) : ∑ t, (correction g U t j / denom g t)^2 ≤ 1 := by
  calc
    _ ≤ ∑ t, (correction g U t j / sigma)^2 := by
      apply Finset.sum_le_sum
      intro t _
      unfold denom
      split
      · exact le_rfl
      · rw [div_pow,div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num [sigma]) (by norm_num [sigma])
    _ ≤ 1 := by
      rw [div_sq_sum]
      have a := cols j
      unfold cap sigma at a
      unfold sigma
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (1/5120)^2)]
      linarith [correction_sq_col tri j]


def scaled (w : E → Fin n → ℝ) (N : E → ℝ) (e : E) (t : Fin n) := w e t / (2*N e)

theorem scaled_norm (norm : ∀ e, ∑ t, (w e t)^2 = (N e)^2) (e : E) :
    ∑ t, scaled w N e t ^ 2 ≤ 1/4 := by
  unfold scaled
  rw [div_sq_sum,norm]
  by_cases h : N e = 0
  · simp [h]
  · have h0 : 0 < (2*N e)^2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero h)
    rw [div_le_iff₀ h0]
    exact le_of_eq (by ring)

theorem scaled_comp (e : E) (j : Fin k) :
    composed (w e) U j / (2*N e) = ∑ t, scaled w N e t * U t j := by
  simp only [composed,scaled,div_eq_mul_inv,Finset.sum_mul]
  exact Fintype.sum_congr _ _ fun t => by ring

theorem residual_row
    (orth : ∀ i j, i ≠ j → ∑ t, U t i * U t j = 0)
    (cols : ∀ i, ∑ t, (U t i)^2 ≤ cap)
    (norm : ∀ e, ∑ t, (w e t)^2 = (N e)^2) (e : E) :
    ∑ j, (composed (w e) U j / (2*N e))^2 ≤ 1 := by
  simp only [scaled_comp]
  have hc : 0 ≤ cap := by norm_num [cap,sigma]
  refine (bessel (fun i t => U t i) cap hc orth cols (scaled w N e)).trans ?_
  exact (mul_le_mul_of_nonneg_left (scaled_norm norm e) hc).trans (by norm_num [cap,sigma])

variable [Fintype E]

theorem residual_col
    (cols : ∀ i, ∑ t, (U t i)^2 ≤ cap)
    (norm : ∀ e, ∑ t, (w e t)^2 = (N e)^2)
    (disj : ∀ e f, e ≠ f → ∀ t, w e t * w f t = 0) (j : Fin k) :
    ∑ e, (composed (w e) U j / (2*N e))^2 ≤ 1 := by
  have o : ∀ e f, e ≠ f → ∑ t, scaled w N e t * scaled w N f t = 0 := by
    intro e f h
    simp only [scaled,div_mul_div_comm,disj e f h,zero_div,Finset.sum_const_zero]
  have b := bessel (scaled w N) (1/4) (by norm_num) o (scaled_norm norm) (fun t => U t j)
  have a (e : E) : composed (w e) U j / (2*N e) = ∑ t, U t j * scaled w N e t := by
    rw [scaled_comp]
    exact Fintype.sum_congr _ _ fun _ => mul_comm _ _
  simp only [a]
  exact b.trans ((mul_le_mul_of_nonneg_left (cols j) (by norm_num : (0:ℝ) ≤ 1/4)).trans
    (by norm_num [cap,sigma]))

theorem tests_admissible (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (orth : ∀ i j, i ≠ j → ∑ t, U t i * U t j = 0)
    (cols : ∀ i, ∑ t, (U t i)^2 ≤ cap)
    (norm : ∀ e, ∑ t, (w e t)^2 = (N e)^2)
    (disj : ∀ e f, e ≠ f → ∀ t, w e t * w f t = 0) :
    Admissible (tests g U w N) := by
  constructor
  · intro j
    exact ⟨.inl j,fun x => by simp [form,tests,ite_mul]⟩
  · rintro (i | (t | e))
    · exact (unit_sq i).le
    · exact scaled_row hg tri (U_rows orth cols) t
    · exact residual_row orth cols norm e
  · intro j
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [tests]
    have one : ∑ i, (if j = i then (1:ℝ) else 0)^2 = 1 := by simp [ite_pow]
    rw [one]
    linarith only [scaled_col tri cols j,residual_col cols norm disj j]

#print axioms tests_admissible


/-- Actual label residual, after subtracting the column weighted by the maximum. -/
def residual (left right : Fin n → E) (a b : Fin n → ℝ) (e : E) (t : Fin n) :=
  (if e = left t then a t - max (a t) (b t) else 0) -
  (if e = right t then b t - max (a t) (b t) else 0)

omit [Fintype E] in
theorem residual_disjoint (left right : Fin n → E) (a b : Fin n → ℝ)
    (e f : E) (hne : e ≠ f) (t : Fin n) :
    residual left right a b e t * residual left right a b f t = 0 := by
  unfold residual
  rcases le_total (a t) (b t) with h|h
  · by_cases e1 : e = left t
    · have f1 : f ≠ left t := fun u => hne (e1.trans u.symm)
      simp [max_eq_right h,f1]
    · simp [max_eq_right h,e1]
  · by_cases e1 : e = right t
    · have f1 : f ≠ right t := fun u => hne (e1.trans u.symm)
      simp [max_eq_left h,f1]
    · simp [max_eq_left h,e1]

/-- Terminal test construction, including the check of all row and column hypotheses.
No payoff tree or admissibility certificate is an input. -/
theorem terminal_tests (hg : StrictMono g)
    (tri : ∀ t j, t ≤ g j → correction g U t j = 0)
    (orth : ∀ i j, i ≠ j → ∑ t, U t i * U t j = 0)
    (cols : ∀ i, ∑ t, (U t i)^2 ≤ cap)
    (C : E → Fin n → ℝ) (cu : ∀ e j, composed (C e) U j = 0)
    (left right : Fin n → E) (a b : Fin n → ℝ)
    (size : ∀ e, 0 ≤ N e)
    (norm : ∀ e, ∑ t, (residual left right a b e t)^2 = (N e)^2)
    (F : ℝ → ℝ) (hf : ∀ v, 0 ≤ F v)
    (analytic : ∀ A : (Fin k ⊕ Fin n ⊕ E) → Fin k → ℝ,
      Admissible A → TranslationEstimates (smooth A F)) :
    ∃ u, Payoff g C (residual left right a b) N u := by
  have zero : ∀ e, N e = 0 → ∀ t, residual left right a b e t = 0 := by
    intro e he t
    have h := Finset.single_le_sum (f := fun j => (residual left right a b e j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
    rw [norm,he] at h
    nlinarith
  exact payoff_from_density hg tri C cu size zero F hf
    (analytic _ (tests_admissible hg tri orth cols norm (residual_disjoint left right a b)))

omit [Fintype E] in
theorem Payoff.siblings {C : E → Fin n → ℝ} {u : (Fin n → Bool) → Point (Fin n)}
    (P : Payoff g C w N u) (i : Fin k) (p m : Fin n → Bool)
    (past : Past (g i) p m) (pos : p (g i) = true) (neg : m (g i) = false)
    (qp qm : ℝ) :
    qp - qm - (7/4)*|qp + qm| ≤ qp * u p (g i) + qm * u m (g i) := by
  obtain ⟨h,e⟩ := P.good i p
  specialize e m past
  simp only [pos,neg,sign,ite_true,Bool.false_eq_true,ite_false] at h e
  have a := neg_le_abs ((u p (g i) - 1) * (qp + qm))
  rw [abs_mul] at a
  have b := a.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  rw [show u m (g i) = u p (g i) - 2 by linarith]
  linarith

#print axioms terminal_tests
#print axioms Payoff.siblings
end Terminal
end StaticGeom

