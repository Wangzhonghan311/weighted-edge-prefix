import Double
import Spec
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Lemma 8. All scales use one finite list of actual translations.
The first witness owns its right boundary, even if it is itself a grid point. -/
noncomputable section
namespace ShiftGeom
open Double Cross
set_option maxHeartbeats 800000

/-- A cyclic shift extended to all naturals so that rotation also holds
outside the sampling list, as required by Double.Uniform. -/
def turn (N m x : ℕ) := if x < N-m then x+m else x-(N-m)

theorem turn_perm {N m : ℕ} (h : m ≤ N) :
    ((List.range N).map (turn N m)).Perm (List.range N) := by
  have split : List.range N =
      List.range (N-m) ++ (List.range m).map (fun i => N-m+i) := by
    simpa only [Nat.sub_add_cancel h] using (List.range_add (n := N-m) (m := m))
  have split' : List.range N =
      List.range m ++ (List.range (N-m)).map (fun i => m+i) := by
    simpa only [Nat.add_sub_of_le h] using (List.range_add (n := m) (m := N-m))
  have lo : (List.range (N-m)).map (turn N m) =
      (List.range (N-m)).map (fun i => m+i) := by
    apply List.map_congr_left
    intro i hi
    simp [turn, List.mem_range.mp hi, Nat.add_comm i m]
  have hi : ((List.range m).map (fun i => N-m+i)).map (turn N m) =
      List.range m := by
    rw [List.map_map]
    simp [Function.comp_def, turn]
  conv => lhs; rw [split, List.map_append, lo, hi]
  conv => rhs; rw [split']
  exact List.perm_append_comm

def idx (o w t : ℝ) : ℤ := ⌈(t-o)/w⌉
def edge (o w : ℝ) (j : ℤ) := o + j*w
def remTo (o w t : ℝ) := edge o w (idx o w t) - t
def Inside (o w : ℝ) (j : ℤ) (t : ℝ) :=
  edge o w j - w < t ∧ t ≤ edge o w j

variable {o w t u v q : ℝ} {j : ℤ}

theorem idx_iff (hw : 0 < w) : idx o w t = j ↔ Inside o w j t := by
  unfold idx Inside edge
  rw [Int.ceil_eq_iff, lt_div_iff₀ hw, div_le_iff₀ hw]
  constructor <;> intro h <;> constructor <;> linarith

theorem owns (hw : 0 < w) (o t : ℝ) : Inside o w (idx o w t) t :=
  (idx_iff hw).mp rfl

theorem rem_bounds (hw : 0 < w) (o t : ℝ) :
    0 ≤ remTo o w t ∧ remTo o w t < w := by
  obtain ⟨l,r⟩ := owns hw o t
  unfold remTo
  constructor <;> linarith

theorem rem_eq (hw : 0 < w) {d : ℝ} (hd : 0 ≤ d) (hd' : d < w)
    (he : edge o w j - t = d) : remTo o w t = d := by
  have h : Inside o w j t := ⟨by linarith, by linarith⟩
  unfold remTo
  rw [(idx_iff hw).mpr h, he]

theorem rem_turn (hq : 0 < q) (o' : ℝ) (k : ℤ)
    (shift : o' = o + q - k*(4*q)) :
    remTo o' (4*q) t = remTo o (4*q) t + q ∨
    remTo o' (4*q) t = remTo o (4*q) t - 3*q := by
  have hw : 0 < 4*q := by positivity
  obtain ⟨l,r⟩ := rem_bounds hw o t
  by_cases h : remTo o (4*q) t + q < 4*q
  · left
    apply rem_eq (j := idx o (4*q) t + k) hw (by linarith) h
    unfold remTo edge
    rw [shift, Int.cast_add]
    ring
  · right
    apply rem_eq (j := idx o (4*q) t + k - 1) hw (by linarith) (by linarith)
    unfold remTo edge
    rw [shift, Int.cast_sub, Int.cast_add, Int.cast_one]
    ring

structure Family where
  B : ℝ
  H : ℝ
  K : ℕ
  base_pos : 0 < B
  H_pos : 0 < H

namespace Family
variable (F : Family)
def b (k : ℕ) := F.B / 2^k
def quarter (k : ℕ) := 4*F.H*F.b k
def width (k : ℕ) := 4*F.quarter k
def size := 4 * 2^F.K
def xs := List.range F.size
def origin (x : ℕ) := x * F.quarter F.K - F.width 0
def step (k : ℕ) : ℕ := 2^(F.K-k)
def phase (k : ℕ) (t v : ℝ) : Phase ℕ ℝ where
  q := F.quarter k
  span := v-t
  offset x := remTo (F.origin x) (F.width k) t
  rotate := turn F.size (F.step k)

theorem b_pos (k : ℕ) : 0 < F.b k := div_pos F.base_pos (by positivity)
theorem q_pos (k : ℕ) : 0 < F.quarter k :=
  mul_pos (mul_pos (by norm_num) F.H_pos) (F.b_pos _)
theorem width_pos (k : ℕ) : 0 < F.width k := mul_pos (by norm_num) (F.q_pos k)
theorem size_pos : 0 < F.size := by unfold size; positivity
theorem nonempty : F.xs ≠ [] := List.range_ne_nil.mpr F.size_pos.ne'

theorem step_le (k : ℕ) : F.step k ≤ F.size := by
  have h : (2:ℕ)^(F.K-k) ≤ 2^F.K := Nat.pow_le_pow_right (by decide) (by omega)
  unfold step size
  omega

theorem step_shift {k : ℕ} (hk : k ≤ F.K) :
    (F.step k : ℝ) * F.quarter F.K = F.quarter k := by
  unfold step quarter b
  push_cast
  rw [show (2:ℝ)^F.K = 2^(F.K-k) * 2^k by rw [← pow_add, Nat.sub_add_cancel hk]]
  field_simp

theorem period (k : ℕ) : (F.size : ℝ) * F.quarter F.K =
    (2:ℝ)^k * F.width k := by
  unfold size width quarter b
  push_cast
  field_simp

theorem origin_turn {k : ℕ} (hk : k ≤ F.K) (x : ℕ) :
    ∃ z : ℤ, F.origin (turn F.size (F.step k) x) =
      F.origin x + F.quarter k - z * F.width k := by
  unfold origin turn
  split
  · exact ⟨0, by rw [Nat.cast_add, add_mul, F.step_shift hk]; push_cast; ring⟩
  · rename_i hx
    refine ⟨(2:ℤ)^k, ?_⟩
    rw [Nat.cast_sub (le_of_not_gt hx), Nat.cast_sub (F.step_le k), sub_mul,
      sub_mul, F.step_shift hk, F.period k]
    push_cast
    ring

theorem uniform {k : ℕ} (hk : k ≤ F.K) (short : v-t ≤ F.quarter k) :
    Uniform F.xs (F.phase k t v) := by
  refine ⟨F.q_pos k, short, fun x => rem_bounds (F.width_pos k) _ _, ?_,
    turn_perm (F.step_le k)⟩
  intro x
  obtain ⟨z,h⟩ := F.origin_turn hk x
  exact rem_turn (F.q_pos k) _ z h

theorem hit_rate {k : ℕ} (hk : k ≤ F.K) (short : v-t ≤ F.quarter k) :
    tot F.xs (fun _ => 3*F.b k) ≤ 4*tot F.xs (hit (F.phase k t v) (F.b k)) :=
  captureLower (F.uniform hk short) (F.b_pos k).le

end Family
#print axioms Family.uniform
#print axioms Family.hit_rate

/-- All three positions belong to this actual coarse cell. -/
def Three (o w t u v : ℝ) (j : ℤ) :=
  Inside o w j t ∧ Inside o w j u ∧ Inside o w j v

theorem three_iff (hw : 0 < w) (tu : t ≤ u) (uv : u ≤ v) :
    Three o w t u v j ↔ idx o w t = j ∧ v-t ≤ remTo o w t := by
  constructor
  · rintro ⟨a,_,c⟩
    have h := (idx_iff hw).mpr a
    refine ⟨h, ?_⟩
    unfold remTo
    rw [h]
    linarith [c.2]
  · rintro ⟨rfl,h⟩
    obtain ⟨l,r⟩ := owns hw o t
    unfold remTo at h
    exact ⟨⟨l,r⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem capture_iff (hw : 0 < w) (tu : t ≤ u) (uv : u ≤ v) :
    (∃ j, Three o w t u v j) ↔ v-t ≤ remTo o w t :=
  ⟨fun ⟨_,h⟩ => ((three_iff hw tu uv).mp h).2,
   fun h => ⟨_, (three_iff hw tu uv).mpr ⟨rfl,h⟩⟩⟩

theorem Family.hit_grid (F : Family) (k x : ℕ) (tu : t ≤ u) (uv : u ≤ v) :
    hit (F.phase k t v) (F.b k) x =
      @ite ℝ (∃ j, Three (F.origin x) (F.width k) t u v j)
        (Classical.propDecidable _) (F.b k) 0 := by
  classical
  rw [capture_iff (F.width_pos k) tu uv]
  unfold hit
  simp only [Family.phase]
  by_cases h : remTo (F.origin x) (F.width k) t < v-t
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

/-- The actual count of captured translates, independent of the mass. -/
theorem Family.three_quarters (F : Family) {k : ℕ} (hk : k ≤ F.K)
    (tu : t ≤ u) (uv : u ≤ v) (short : v-t ≤ F.quarter k) :
    3*(F.xs.length : ℝ) ≤ 4*((F.xs.filter (fun x =>
      @decide (∃ j, Three (F.origin x) (F.width k) t u v j)
        (Classical.propDecidable _))).length : ℝ) := by
  classical
  have h := captureLower (F.uniform hk short) (show (0:ℝ) ≤ 1 by norm_num)
  have left (l : List ℕ) : tot l (fun _ => (3:ℝ)*1) = 3*(l.length : ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih => rw [Cross.cons, ih, List.length_cons]; push_cast; ring
  have right (l : List ℕ) : tot l (hit (F.phase k t v) 1) =
      ((l.filter (fun x => decide (∃ j, Three (F.origin x) (F.width k) t u v j))).length : ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [Cross.cons, ih, List.filter_cons]
      by_cases c : v-t ≤ remTo (F.origin a) (F.width k) t
      · have cap := (capture_iff (o := F.origin a) (F.width_pos k) tu uv).mpr c
        simp [cap, hit, phase, not_lt.mpr c, add_comm]
      · have cap := mt (capture_iff (o := F.origin a) (F.width_pos k) tu uv).mp c
        simp [cap, hit, phase, lt_of_not_ge c]
  rwa [left, right] at h

/-- Coordinates on a coarse cell measured from its left endpoint. -/
def tick (a d : ℝ) (i : ℕ) := a + i*d
def up (a d u : ℝ) := (⌈(u-a)/d⌉ : ℤ).toNat
def down (a d v : ℝ) := (⌊(v-a)/d⌋ : ℤ).toNat

theorem tick_mono {d : ℝ} (hd : 0 < d) (a : ℝ) : Monotone (tick a d) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd.le) _

theorem inward {a d : ℝ} {n : ℕ} (hd : 0 < d) (au : a ≤ u)
    (uv : u ≤ v) (vn : v ≤ tick a d n) :
    (u ≤ tick a d (up a d u) ∧ tick a d (up a d u) ≤ u+d) ∧
    (v-d ≤ tick a d (down a d v) ∧ tick a d (down a d v) ≤ v) ∧
    down a d v ≤ n ∧ up a d u ≤ n := by
  have hu : (0:ℤ) ≤ ⌈(u-a)/d⌉ := Int.ceil_nonneg (div_nonneg (sub_nonneg.mpr au) hd.le)
  have hv : (0:ℤ) ≤ ⌊(v-a)/d⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr (au.trans uv)) hd.le)
  have UL := (div_le_iff₀ hd).mp (Int.le_ceil ((u-a)/d))
  have UR := (lt_div_iff₀ hd).mp (show (⌈(u-a)/d⌉ : ℝ)-1 < (u-a)/d by
    linarith [Int.ceil_lt_add_one ((u-a)/d)])
  have VL := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((v-a)/d))
  have VR := (le_div_iff₀ hd).mp (Int.floor_le ((v-a)/d))
  have cast (z : ℤ) (hz : 0 ≤ z) : (z.toNat : ℝ) = (z : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
  unfold tick at vn ⊢
  unfold up down
  rw [cast _ hu, cast _ hv]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [cast _ hv]
    exact le_of_mul_le_mul_right (by linarith) hd
  · have hn : ⌈(u-a)/d⌉ ≤ (n:ℤ) := by
      rw [Int.ceil_le, Int.cast_natCast, div_le_iff₀ hd]
      linarith
    omega

theorem Family.refine_width (F : Family) (k J : ℕ) :
    ((2^J:ℕ) : ℝ) * F.width (k+J) = F.width k := by
  unfold width quarter b
  push_cast
  rw [pow_add]
  field_simp

theorem Family.mesh (F : Family) (k J : ℕ)
    (fine : 2^84 * (16*F.H) ≤ (2:ℝ)^J) :
    F.width (k+J) ≤ F.b k / 2^84 := by
  have h := mul_le_mul_of_nonneg_right fine (F.b_pos k).le
  have r := F.refine_width k J
  push_cast at r
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^84)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^J)
  rw [← mul_assoc, r]
  unfold Family.width Family.quarter
  linarith

#print axioms Family.three_quarters
#print axioms inward

/- The original row parameter separates the two sides of each depth
change, e.g. using a constant-clock interval for the change. The clock
is cumulative assigned length, constant on the exterior extensions.
We charge its increments, never the auxiliary positive time increments. -/
structure Clock where
  s : ℝ → ℝ
  mono : Monotone s
  cont : Continuous s
  length : ℝ
  lower : ∀ t, 0 ≤ s t
  upper : ∀ t, s t ≤ length

structure Stretch where
  c : Clock
  δ : ℝ
  pos : 0 < δ

namespace Stretch
variable (P : Stretch)
def time (x : ℝ) := P.c.s x + P.δ*x

theorem strict : StrictMono P.time := by
  intro a b ab
  exact add_lt_add_of_le_of_lt (P.c.mono ab.le) (mul_lt_mul_of_pos_left ab P.pos)

theorem zero_step {a b : ℝ} (ab : a < b) (flat : P.c.s a = P.c.s b) :
    0 < P.time b - P.time a ∧ P.time b - P.time a = P.δ*(b-a) := by
  refine ⟨sub_pos.mpr (P.strict ab), ?_⟩
  unfold time
  rw [flat]
  ring

theorem onto : Function.Surjective P.time := by
  intro y
  have h : Continuous P.time := P.c.cont.add (continuous_id.const_mul P.δ)
  apply intermediate_value_univ ((y-P.c.length)/P.δ) (y/P.δ) h
  constructor
  · unfold time
    rw [mul_div_cancel₀ _ P.pos.ne']
    linarith [P.c.upper ((y-P.c.length)/P.δ)]
  · unfold time
    rw [mul_div_cancel₀ _ P.pos.ne']
    linarith [P.c.lower (y/P.δ)]

def back := Function.surjInv P.onto
@[simp] theorem time_back (x : ℝ) : P.time (P.back x) = x := Function.surjInv_eq P.onto x
@[simp] theorem back_time (x : ℝ) : P.back (P.time x) = x :=
  P.strict.injective (P.time_back _)
theorem ordered : Monotone P.back := by
  intro x y h
  apply P.strict.le_iff_le.mp
  simpa using h

def cost (x : ℝ) := P.c.s (P.back x)

theorem cost_le (uv : u ≤ v) : P.cost v - P.cost u ≤ v-u := by
  have l := P.time_back u
  have r := P.time_back v
  unfold time at l r
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (P.ordered uv) P.pos.le]

theorem partition (f : ℕ → ℝ) (n : ℕ) :
    tot (List.range n) (fun i => P.cost (f (i+1)) - P.cost (f i)) ≤ P.c.length := by
  rw [Double.telescope (fun i => P.cost (f i))]
  exact (sub_le_self _ (P.c.lower _)).trans (P.c.upper _)

end Stretch

def Family.stretch (F : Family) (c : Clock) (T : ℝ) : Stretch :=
  ⟨c, F.H * F.b F.K / (|T|+1),
    div_pos (mul_pos F.H_pos (F.b_pos _)) (by positivity)⟩

theorem Family.b_anti (F : Family) : Antitone F.b := by
  intro i k h
  exact div_le_div_of_nonneg_left F.base_pos.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

/-- T is the duration bound on the finite row in its original parameter.
The same perturbation works simultaneously at every occupied scale. -/
theorem Family.short (F : Family) (c : Clock) {T : ℝ} {k : ℕ} (hk : k ≤ F.K)
    (bound : v-t ≤ T) (budget : c.s v - c.s t ≤ F.H*F.b k) :
    (F.stretch c T).time v - (F.stretch c T).time t ≤ F.quarter k := by
  have a : (F.stretch c T).δ * (v-t) ≤ (F.stretch c T).δ * (|T|+1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self T]) (F.stretch c T).pos.le
  have b : (F.stretch c T).δ * (|T|+1) = F.H * F.b F.K :=
    div_mul_cancel₀ _ (by positivity)
  have d := mul_le_mul_of_nonneg_left (F.b_anti hk) F.H_pos.le
  have e := mul_pos F.H_pos (F.b_pos k)
  change c.s v + (F.stretch c T).δ*v - (c.s t + (F.stretch c T).δ*t) ≤ 4*F.H*F.b k
  linarith

#print axioms Stretch.zero_step
#print axioms Stretch.onto
#print axioms Stretch.partition
#print axioms Family.short

/-- Extended price path before the clock change. Only the original
projected-motion inequality is needed, including on the exterior tails. -/
structure Path (X : Type) where
  P : Stretch
  z : ℝ → X
  depth : ℝ → ℕ
  N : ℕ → X → X → ℝ
  D : ℕ → X → X → ℝ
  refl : ∀ r a, D r a a = 0
  sym : ∀ r a b, D r a b = D r b a
  tri : ∀ r a b c, D r a c ≤ D r a b + D r b c
  proj : ∀ r s, r ≤ s → ∀ a b, D r a b ≤ D s a b
  symN : ∀ r a b, N r a b = N r b a
  triN : ∀ r a b c, N r a c ≤ N r a b + N r b c
  lower : ∀ r a b, N r a b ≤ 5*D r a b
  upper : ∀ r a b, D r a b ≤ 3*N r a b
  motion : ∀ r x y, x ≤ y → (∀ t, x ≤ t → t ≤ y → r ≤ depth t) →
    N r (z x) (z y) ≤ P.c.s y - P.c.s x

variable {X : Type}
namespace Path
variable (p : Path X)
def curve (x : ℝ) := p.z (p.P.back x)
def ht (x : ℝ) := p.depth (p.P.back x)
def base (a b : ℝ) := sInf {r | ∃ x, a ≤ x ∧ x ≤ b ∧ p.ht x = r}

theorem low {a b x : ℝ} (ax : a ≤ x) (xb : x ≤ b) :
    p.base a b ≤ p.ht x :=
  Nat.sInf_le (s := {r | ∃ y, a ≤ y ∧ y ≤ b ∧ p.ht y = r}) ⟨x,ax,xb,rfl⟩

theorem attains {a b : ℝ} (ab : a ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ p.ht x = p.base a b :=
  Nat.sInf_mem (s := {r | ∃ y, a ≤ y ∧ y ≤ b ∧ p.ht y = r})
    ⟨p.ht a,a,le_rfl,ab,rfl⟩

theorem move {r : ℕ} (uv : u ≤ v) (h : ∀ x, u ≤ x → x ≤ v → r ≤ p.ht x) :
    p.N r (p.curve u) (p.curve v) ≤ p.P.cost v - p.P.cost u := by
  apply p.motion _ _ _ (p.P.ordered uv)
  intro t l r'
  have a := p.P.strict.monotone l
  have b := p.P.strict.monotone r'
  rw [p.P.time_back] at a b
  simpa [ht] using h (p.P.time t) a b

/-- Clamping the depth from below only affects indices beyond the last tick. -/
def view (a d : ℝ) (n : ℕ) : View X ℝ where
  D := p.D
  row i := p.curve (tick a d i)
  depth i := max (p.base a (tick a d n)) (p.base (tick a d i) (tick a d (i+1)))
  base := p.base a (tick a d n)
  last := n

def sample (a d : ℝ) : Sampling X ℝ := ⟨p.N, tick a d, p.curve⟩

theorem geom (a d : ℝ) (n : ℕ) : Geometry (p.view a d n) :=
  ⟨p.refl,p.sym,p.tri,p.proj,fun _ => le_max_left _ _⟩

theorem sampled (a : ℝ) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    Sampled (p.view a d n) (p.sample a d) :=
  ⟨p.symN,p.triN,p.lower,p.upper,fun _ _ h => tick_mono hd a h,fun _ _ => rfl⟩

@[simp] theorem tick_zero (a d : ℝ) : tick a d 0 = a := by simp [tick]

theorem depth_eq (a : ℝ) {d : ℝ} (hd : 0 < d) {i n : ℕ} (hi : i < n) :
    (p.view a d n).depth i = p.base (tick a d i) (tick a d (i+1)) := by
  apply max_eq_right
  obtain ⟨x,l,r,h⟩ := p.attains (tick_mono hd a (Nat.le_succ i))
  have ai := tick_mono hd a (Nat.zero_le i)
  rw [tick_zero] at ai
  rw [← h]
  exact p.low (ai.trans l) (r.trans (tick_mono hd a hi))

end Path

/-- One ordered double visit before reparameterization. pre is an old
side of the birth change, hence costs no extra assigned length. -/
structure Mark (X : Type) where
  k : ℕ
  pre : ℝ
  firstTime : ℝ
  secondTime : ℝ
  birth : ℕ
  first : X
  second : X
  right : Bool

namespace Mark
variable (m : Mark X)
def t₀ (p : Path X) := p.P.time m.pre
def u₀ (p : Path X) := p.P.time m.firstTime
def v₀ (p : Path X) := p.P.time m.secondTime
def rounded (p : Path X) (a d : ℝ) : Visit X :=
  ⟨up a d (m.u₀ p), down a d (m.v₀ p), m.birth, m.first, m.second⟩
def marked := if m.right then m.second else m.first
end Mark

structure VisitData (p : Path X) (F : Family) (m : Mark X) : Prop where
  scale : m.k ≤ F.K
  early : p.depth m.pre < m.birth
  before : m.pre ≤ m.firstTime
  order : m.firstTime ≤ m.secondTime
  deep : ∀ y, m.firstTime ≤ y → y ≤ m.secondTime → m.birth ≤ p.depth y
  first : p.N m.birth m.first (p.z m.firstTime) ≤ F.b m.k / 2^84
  second : p.N m.birth m.second (p.z m.secondTime) ≤ F.b m.k / 2^84
  gap : 2*F.b m.k < 5*p.N m.birth m.first m.second
  diameter : p.N m.birth m.first m.second ≤ 64*F.b m.k
  gain : F.b m.k ≤ 26624*(p.D m.birth m.first m.second -
    p.D (m.birth-1) m.first m.second)

variable {p : Path X} {F : Family} {m : Mark X}

theorem VisitData.order_time (h : VisitData p F m) :
    m.t₀ p ≤ m.u₀ p ∧ m.u₀ p ≤ m.v₀ p :=
  ⟨p.P.strict.monotone h.before, p.P.strict.monotone h.order⟩

theorem VisitData.interior (h : VisitData p F m) (x : ℝ)
    (l : m.u₀ p ≤ x) (r : x ≤ m.v₀ p) : m.birth ≤ p.ht x := by
  have i := p.P.ordered l
  have j := p.P.ordered r
  simp only [Mark.u₀, Mark.v₀, Stretch.back_time] at i j
  exact h.deep _ i j

/-- Actual rounded window, on a specified coarse cell. -/
theorem window {a d : ℝ} {n : ℕ} (h : VisitData p F m)
    (hd : 0 < d) (small : d ≤ F.b m.k / 2^84)
    (left : a ≤ m.t₀ p) (right : m.v₀ p ≤ tick a d n) :
    Window (p.view a d n) (p.sample a d) (F.b m.k) (F.b m.k / 2^84)
      (m.rounded p a d) (m.u₀ p) (m.v₀ p) := by
  obtain ⟨tu,uv⟩ := h.order_time
  obtain ⟨il,ir,hi,_⟩ := inward hd (left.trans tu) uv right
  refine ⟨F.b_pos _, ?_, ?_, ?_, ?_, uv, ?_, ?_, ⟨il.1, ?_⟩, ⟨?_,ir.2⟩, hi,
    h.gap, h.diameter, h.gain⟩
  · have := F.b_pos m.k
    norm_num
    linarith
  · have e := p.low left (tu.trans (uv.trans right))
    simp only [Path.ht, Mark.t₀, Stretch.back_time] at e
    exact lt_of_le_of_lt e h.early
  · simpa [Path.sample, Path.curve, Mark.u₀, Mark.rounded] using h.first
  · simpa [Path.sample, Path.curve, Mark.v₀, Mark.rounded] using h.second
  · intro x y l xy r
    exact (p.move xy (fun z xz zy => h.interior z (l.trans xz) (zy.trans r))).trans
      (p.P.cost_le xy)
  · intro i l r
    obtain ⟨x,lx,xr,hx⟩ := p.attains (tick_mono hd a (Nat.le_succ i))
    apply le_max_of_le_right
    rw [← hx]
    exact h.interior x (l.trans lx) (xr.trans r)
  · exact il.2.trans (by linarith)
  · exact le_trans (by linarith) ir.1

#print axioms Path.depth_eq
#print axioms window

def theta : ℝ := 1/2^72

/-- Row hypotheses in the original time parameter. There is no grid,
sampling list, packing order, or accounting identity among the inputs. -/
structure Board (X : Type) where
  p : Path X
  F : Family
  g : ℕ
  gp : 0 < g
  resolution : 2^84 * (16*F.H) ≤ (2:ℝ)^(512*g)
  marks : List (Mark X)
  nd : marks.Nodup
  valid : ∀ m ∈ marks, VisitData p F m
  start : ∀ m ∈ marks, 0 ≤ m.pre
  T : ℝ
  stretched : p.P = F.stretch p.P.c T
  duration : ∀ m ∈ marks, m.secondTime - m.pre ≤ T
  budget : ∀ m ∈ marks, p.P.c.s m.secondTime - p.P.c.s m.pre ≤ F.H * F.b m.k
  sep : ∀ m ∈ marks, ∀ z ∈ marks, m ≠ z → m.k = z.k →
    theta * F.b m.k < p.N (min m.birth z.birth) m.marked z.marked

namespace Board
variable (B : Board X)
def J := 512*B.g
def M := 2^B.J
def fineStep (k : ℕ) := B.F.width (k+B.J)
def a (x k i : ℕ) := tick (B.F.origin x) (B.F.width k) i
def r (x k i : ℕ) (z : Mark X) := z.rounded B.p (B.a x k i) (B.fineStep k)
def ph (z : Mark X) := B.F.phase z.k (z.t₀ B.p) (z.v₀ B.p)
def owner (x : ℕ) (z : Mark X) :=
  (idx (B.F.origin x) (B.F.width z.k) (z.t₀ B.p)).toNat - 1
def caught (x : ℕ) (z : Mark X) := (B.ph z).span ≤ (B.ph z).offset x
def pick (x k i : ℕ) (z : Mark X) : Bool :=
  decide (z.k = k ∧ B.owner x z = i ∧ (B.ph z).span ≤ (B.ph z).offset x)
def chosen (x k i : ℕ) := B.marks.filter (B.pick x k i)
def left (x k i : ℕ) :=
  ((B.chosen x k i).filter (fun z => !z.right)).mergeSort
    (fun y z => decide ((B.r x k i y).lo ≤ (B.r x k i z).lo))
def right (x k i : ℕ) :=
  ((B.chosen x k i).filter Mark.right).mergeSort
    (fun y z => decide ((B.r x k i z).hi ≤ (B.r x k i y).hi))

def batch (x k i : ℕ) : Batch X ℝ where
  view := B.p.view (B.a x k i) (B.fineStep k) B.M
  b := B.F.b k
  d := theta * B.F.b k / 40
  err := 6 * (B.F.b k / 2^84)
  left := (B.left x k i).map (B.r x k i)
  right := (B.right x k i).map (B.r x k i)

theorem rot (hm : m ∈ B.marks) : Uniform B.F.xs (B.ph m) := by
  have hk := (B.valid m hm).scale
  apply B.F.uniform hk
  unfold Mark.v₀ Mark.t₀
  have t := B.F.short B.p.P.c hk (B.duration m hm) (B.budget m hm)
  rw [← B.stretched] at t
  exact t

theorem width_step (k : ℕ) : (B.M:ℝ) * B.fineStep k = B.F.width k :=
  B.F.refine_width k B.J

theorem finish (x k i : ℕ) : tick (B.a x k i) (B.fineStep k) B.M = B.a x k (i+1) := by
  unfold a tick
  rw [B.width_step, Nat.cast_add, Nat.cast_one]
  ring

theorem pre_pos {x : ℕ} (hx : x ∈ B.F.xs) (hm : m ∈ B.marks) :
    B.F.origin x < m.t₀ B.p := by
  have xx : (x:ℝ) < B.F.size := Nat.cast_lt.mpr (List.mem_range.mp hx)
  have neg := mul_lt_mul_of_pos_right xx (B.F.q_pos B.F.K)
  rw [B.F.period 0, pow_zero, one_mul] at neg
  exact lt_of_lt_of_le (sub_neg.mpr neg)
    (add_nonneg (B.p.P.c.lower _) (mul_nonneg B.p.P.pos.le (B.start m hm)))

theorem owner_spec {x : ℕ} (hx : x ∈ B.F.xs) (hm : m ∈ B.marks) :
    B.a x m.k (B.owner x m) < m.t₀ B.p ∧
    m.t₀ B.p ≤ B.a x m.k (B.owner x m + 1) ∧
    (B.ph m).offset x = B.a x m.k (B.owner x m + 1) - m.t₀ B.p := by
  let z := idx (B.F.origin x) (B.F.width m.k) (m.t₀ B.p)
  have hw := B.F.width_pos m.k
  have hr := B.pre_pos hx hm
  have hz : 0 < z := by
    have : (0:ℝ) < ↑z := lt_of_lt_of_le (div_pos (sub_pos.mpr hr) hw) (Int.le_ceil _)
    exact_mod_cast this
  have eq : ((B.owner x m : ℕ) : ℝ) + 1 = (z:ℝ) := by
    have idz : ((B.owner x m : ℕ) : ℤ) + 1 = z := by
      change ((z.toNat - 1 : ℕ) : ℤ) + 1 = z
      omega
    exact_mod_cast idz
  have he : edge (B.F.origin x) (B.F.width m.k) z = B.a x m.k (B.owner x m + 1) := by
    unfold a tick edge
    rw [Nat.cast_add, Nat.cast_one, eq]
  have ht : Inside (B.F.origin x) (B.F.width m.k) z (m.t₀ B.p) := owns hw _ _
  unfold Inside at ht
  rw [he] at ht
  have s : B.a x m.k (B.owner x m + 1) - B.F.width m.k = B.a x m.k (B.owner x m) := by
    unfold a tick
    push_cast
    ring
  rw [s] at ht
  exact ⟨ht.1,ht.2,congrArg (fun y => y - m.t₀ B.p) he⟩

theorem chosen_iff {x k i : ℕ} :
    m ∈ B.chosen x k i ↔ m ∈ B.marks ∧ m.k = k ∧ B.owner x m = i ∧ B.caught x m := by
  simp [chosen, pick, caught]

/-- Exact geometric criterion for insertion in cell i. Grid index i+1
is the integer index of that cell's right boundary. -/
theorem chosen_iff_three {x k i : ℕ} (hx : x ∈ B.F.xs) :
    m ∈ B.chosen x k i ↔ m ∈ B.marks ∧ m.k = k ∧
      Three (B.F.origin x) (B.F.width k) (m.t₀ B.p) (m.u₀ B.p) (m.v₀ B.p) ((i:ℤ)+1) := by
  rw [B.chosen_iff]
  apply and_congr_right
  intro hm
  apply and_congr_right
  intro hk
  subst k
  obtain ⟨tu,uv⟩ := (B.valid m hm).order_time
  rw [three_iff (B.F.width_pos _) tu uv]
  have h : 0 < idx (B.F.origin x) (B.F.width m.k) (m.t₀ B.p) := by
    unfold idx
    have e := div_pos (sub_pos.mpr (B.pre_pos hx hm)) (B.F.width_pos m.k)
    exact_mod_cast lt_of_lt_of_le e (Int.le_ceil _)
  apply and_congr _ Iff.rfl
  unfold owner
  omega

theorem sides (x k i : ℕ) : (B.left x k i ++ B.right x k i).Perm (B.chosen x k i) := by
  apply (List.Perm.append (List.mergeSort_perm _ _) (List.mergeSort_perm _ _)).trans
  exact List.perm_append_comm.trans (List.filter_append_perm Mark.right _)

theorem chosen_window {x k i : ℕ} (hx : x ∈ B.F.xs) (hc : m ∈ B.chosen x k i) :
    Window (B.batch x k i).view (B.p.sample (B.a x k i) (B.fineStep k))
      (B.F.b k) (B.F.b k / 2^84) (B.r x k i m) (m.u₀ B.p) (m.v₀ B.p) := by
  obtain ⟨hm,rfl,rfl,c⟩ := B.chosen_iff.mp hc
  obtain ⟨l,_,e⟩ := B.owner_spec hx hm
  apply window (B.valid m hm) (B.F.width_pos _) (B.F.mesh _ _ B.resolution) l.le
  change m.v₀ B.p ≤ tick (B.a x m.k (B.owner x m)) (B.fineStep m.k) B.M
  rw [B.finish]
  unfold caught at c
  rw [e] at c
  change m.v₀ B.p - m.t₀ B.p ≤ _ at c
  linarith

theorem raw {x : ℕ} (hx : x ∈ B.F.xs) (k i : ℕ) :
    Raw theta (B.batch x k i) (B.p.sample (B.a x k i) (B.fineStep k)) (B.F.b k / 2^84) := by
  have nd : (B.left x k i ++ B.right x k i).Nodup :=
    (B.sides x k i).nodup_iff.mpr (B.nd.filter _)
  have f (m : Mark X) (hm : m ∈ B.left x k i ++ B.right x k i) :=
    B.chosen_iff.mp ((B.sides x k i).mem_iff.mp hm)
  refine ⟨B.p.geom _ _ _, B.p.sampled _ (B.F.width_pos _) _,
    div_nonneg (B.F.b_pos _).le (by positivity), ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · change 2^84 * (B.F.b k / 2^84) = B.F.b k
    ring
  · change theta * B.F.b k = 4096 * (B.F.b k / 2^84)
    unfold theta
    ring
  · change theta * B.F.b k = 40 * (theta * B.F.b k / 40)
    ring
  · apply List.pairwise_map.mpr
    apply List.pairwise_and_iff.mpr
    constructor
    · apply List.Pairwise.imp _ (List.pairwise_mergeSort _ _ _)
      · simp
      · simp; intros; omega
      · simp; intros; omega
    · apply (List.nodup_append.mp nd).1.pairwise_of_forall_ne
      intro y hy z hz ne
      obtain ⟨my,ky,_⟩ := f y (List.mem_append_left _ hy)
      obtain ⟨mz,kz,_⟩ := f z (List.mem_append_left _ hz)
      have sy := (List.mem_filter.mp (List.mem_mergeSort.mp hy)).2
      have sz := (List.mem_filter.mp (List.mem_mergeSort.mp hz)).2
      simp only [Bool.not_eq_true'] at sy sz
      simpa [batch, Path.sample, r, Mark.rounded, Mark.marked, sy, sz, ky] using B.sep y my z mz ne (ky.trans kz.symm)
  · apply List.pairwise_map.mpr
    apply List.pairwise_and_iff.mpr
    constructor
    · apply List.Pairwise.imp _ (List.pairwise_mergeSort _ _ _)
      · simp
      · simp; intros; omega
      · simp; intros; omega
    · apply (List.nodup_append.mp nd).2.1.pairwise_of_forall_ne
      intro y hy z hz ne
      obtain ⟨my,ky,_⟩ := f y (List.mem_append_right _ hy)
      obtain ⟨mz,kz,_⟩ := f z (List.mem_append_right _ hz)
      have sy := (List.mem_filter.mp (List.mem_mergeSort.mp hy)).2
      have sz := (List.mem_filter.mp (List.mem_mergeSort.mp hz)).2
      simpa [batch, Path.sample, r, Mark.rounded, Mark.marked, sy, sz, kz] using B.sep z mz y my (Ne.symm ne) (kz.trans ky.symm)
  · intro z hz
    change z ∈ (B.left x k i).map (B.r x k i) ++ (B.right x k i).map (B.r x k i) at hz
    rw [← List.map_append] at hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact ⟨_,_,B.chosen_window hx ((B.sides x k i).mem_iff.mp hy)⟩
#print axioms chosen_iff_three
#print axioms raw

/-- The common finite window can be chosen after the translation.
Only cells which own a first witness can contribute. -/
def rootCount (x : ℕ) := B.marks.foldr (fun z n => max (B.owner x z + 1) n) 0
def count (x l : ℕ) := B.rootCount x * B.M^l
def scale (c l : ℕ) := c + B.J*l
def level (x c : ℕ) : Level X ℝ :=
  fun l => (List.range (B.count x l)).map (B.batch x (B.scale c l))

theorem owner_lt (x l : ℕ) (hm : m ∈ B.marks) : B.owner x m < B.count x l := by
  have root (zs : List (Mark X)) (h : m ∈ zs) :
      B.owner x m + 1 ≤ zs.foldr (fun z n => max (B.owner x z + 1) n) 0 := by
    induction zs with
    | nil => simp at h
    | cons z zs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hp
      · exact le_max_left _ _
      · exact (ih hp).trans (le_max_right _ _)
  have h : 0 < B.M^l := by unfold M; positivity
  exact lt_of_lt_of_le (show B.owner x m < B.rootCount x from root _ hm)
    (Nat.le_mul_of_pos_right _ h)

theorem align_tick (x k i j : ℕ) :
    tick (B.a x k i) (B.fineStep k) j = B.a x (k+B.J) (i*B.M+j) := by
  change B.F.origin x + (i:ℝ)*B.F.width k + (j:ℝ)*B.fineStep k =
    B.F.origin x + ((i*B.M+j:ℕ):ℝ)*B.fineStep k
  rw [← B.width_step k]
  push_cast
  ring

theorem coarse_eq (x k i : ℕ) :
    coarseList (B.batch x k i) = B.p.D (B.p.base (B.a x k i) (B.a x k (i+1)))
      (B.p.curve (B.a x k i)) (B.p.curve (B.a x k (i+1))) := by
  simp only [coarseList, batch, Path.view, Path.tick_zero, B.finish]

theorem child (x k i j : ℕ) (hj : j < B.M) :
    (grid (B.batch x k i).view).len j =
      coarseList (B.batch x (k+B.J) (i*B.M+j)) := by
  rw [B.coarse_eq]
  change B.p.D ((B.p.view (B.a x k i) (B.fineStep k) B.M).depth j)
    (B.p.curve (tick (B.a x k i) (B.fineStep k) j))
    (B.p.curve (tick (B.a x k i) (B.fineStep k) (j+1))) = _
  rw [B.p.depth_eq _ (show 0 < B.fineStep k from B.F.width_pos _) hj,
    B.align_tick, B.align_tick, Nat.add_assoc]

theorem join_aux (x k n : ℕ) :
    ((List.range n).map (B.batch x k)).flatMap pieces =
      ((List.range (n*B.M)).map (B.batch x (k+B.J))).map coarseList := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih,
      Nat.succ_mul, List.range_add, List.map_append, List.map_append]
    apply congrArg (_ ++ ·)
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_map]
    change (List.range B.M).map (grid (B.batch x k n).view).len = _
    apply List.map_congr_left
    intro i hi
    exact B.child _ _ _ i (List.mem_range.mp hi)

theorem join (x c l : ℕ) :
    (B.level x c l).flatMap pieces = (B.level x c (l+1)).map coarseList := by
  have sc : B.scale c (l+1) = B.scale c l + B.J := by
    unfold scale
    rw [Nat.mul_succ, Nat.add_assoc]
  have cnt : B.count x (l+1) = B.count x l * B.M := by
    unfold count
    rw [pow_succ, Nat.mul_assoc]
  unfold level
  rw [sc, cnt, B.join_aux]

def inside (w : Batch X ℝ) :=
  B.p.N w.view.base (w.view.row 0) (w.view.row w.view.last)

theorem inside_le (x k i : ℕ) :
    B.inside (B.batch x k i) ≤ B.p.P.cost (B.a x k (i+1)) - B.p.P.cost (B.a x k i) := by
  simp only [inside, batch, Path.view, Path.tick_zero, B.finish]
  exact B.p.move (tick_mono (B.F.width_pos k) _ (Nat.le_succ i))
    (fun _ l r => B.p.low l r)

theorem partition (x c l : ℕ) :
    tot (B.level x c l) B.inside ≤ B.p.P.c.length := by
  unfold level
  rw [Double.sumMap]
  apply le_trans _ (B.p.P.partition (B.a x (B.scale c l)) (B.count x l))
  exact Cross.mono _ (fun i _ => B.inside_le _ _ i)

open Classical in
/-- A batch may occur at more than one position. Only its sampled
certificate needs a representative, its cost is intrinsic. -/
def repr (x k : ℕ) (w : Batch X ℝ) : ℕ :=
  if h : ∃ i, B.batch x k i = w then h.choose else 0

theorem repr_eq {x c l : ℕ} {w : Batch X ℝ} (hw : w ∈ B.level x c l) :
    B.batch x (B.scale c l) (B.repr x (B.scale c l) w) = w := by
  obtain ⟨i,_,e⟩ := List.mem_map.mp hw
  have h : ∃ i, B.batch x (B.scale c l) i = w := ⟨i,e⟩
  rw [repr, dite_eq_left h]
  exact h.choose_spec

def chain (x c : ℕ) : Chain X ℝ where
  L := B.level x c
  m := B.F.K+1
  inside := B.inside
  samp l w := B.p.sample (B.a x (B.scale c l) (B.repr x (B.scale c l) w))
    (B.fineStep (B.scale c l))
  unit l _ := B.F.b (B.scale c l) / 2^84

theorem realized {x : ℕ} (hx : x ∈ B.F.xs) (c : ℕ) :
    Realized theta B.p.P.c.length (B.chain x c) := by
  refine ⟨?_, fun l _ => B.join x c l, ?_, ?_, ?_, B.partition _ _ _⟩
  · intro l _ w hw
    have h := B.raw hx (B.scale c l) (B.repr x (B.scale c l) w)
    rw [B.repr_eq (x := x) (c := c) (l := l) hw] at h
    exact h
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact B.p.geom _ _ _
  · intro w hw
    let l := B.F.K+1
    have h := B.raw hx (B.scale c l) (B.repr x (B.scale c l) w)
    rw [B.repr_eq (x := x) (c := c) (l := l) hw] at h
    exact h.sampled
  · intro w _
    exact le_rfl

#print axioms join
#print axioms realized

private theorem tot_congr {A : Type} {zs : List A} {f g : A → ℝ}
    (h : ∀ z ∈ zs, f z = g z) : tot zs f = tot zs g :=
  le_antisymm (Cross.mono _ (fun z hz => (h z hz).le))
    (Cross.mono _ (fun z hz => (h z hz).ge))

private theorem tot_at {zs : List ℕ} {i : ℕ} {f : ℕ → ℝ}
    (nd : zs.Nodup) (hi : i ∈ zs) (zero : ∀ j ∈ zs, j ≠ i → f j = 0) :
    tot zs f = f i := by
  induction zs with
  | nil => simp at hi
  | cons j zs ih =>
    obtain ⟨hj,nd'⟩ := List.nodup_cons.mp nd
    rw [Cross.cons]
    by_cases e : j = i
    · subst j
      have h : tot zs f = 0 := Cross.zero _ (fun z hz =>
        zero z (List.mem_cons_of_mem _ hz) (fun eq => hj (eq ▸ hz)))
      rw [h, add_zero]
    · rw [zero j List.mem_cons_self e, zero_add]
      exact ih nd' ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
        (fun z hz => zero z (List.mem_cons_of_mem _ hz))

private theorem filtered {A : Type} (zs : List A) (f : A → Bool) (b : ℝ) :
    tot (zs.filter f) (fun _ => b) = tot zs (fun z => if f z then b else 0) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    by_cases e : f z = true
    · rw [List.filter_cons_of_pos e, Cross.cons, ih, Cross.cons, ite_eq_left e]
    · rw [List.filter_cons_of_neg e, ih, Cross.cons, ite_eq_right e, zero_add]

def fee (x k i : ℕ) (z : Mark X) : ℝ :=
  if B.pick x k i z then B.F.b k else 0

theorem weight_eq (x k i : ℕ) :
    weight (B.batch x k i) = tot B.marks (B.fee x k i) := by
  rw [← Double.weightsTotal]
  unfold Double.weights
  rw [Double.sumMap]
  change tot ((B.left x k i).map (B.r x k i) ++ (B.right x k i).map (B.r x k i))
    (fun _ => B.F.b k) = _
  rw [← List.map_append, Double.sumMap, Double.permTotal _ _ _ (B.sides x k i)]
  exact filtered B.marks (B.pick x k i) (B.F.b k)

def due (x : ℕ) (z : Mark X) := hit (B.ph z) (B.F.b z.k) x

theorem cell_sum (x k l : ℕ) (hm : m ∈ B.marks) :
    tot (List.range (B.count x l)) (fun i => B.fee x k i m) =
      if m.k = k then B.due x m else 0 := by
  rw [tot_at List.nodup_range (List.mem_range.mpr (B.owner_lt x l hm))]
  · unfold fee pick due hit
    by_cases e : m.k = k
    · subst k
      by_cases c : (B.ph m).span ≤ (B.ph m).offset x
      · simp [c, not_lt.mpr c]
      · simp [c, lt_of_not_ge c]
    · simp [e]
  · intro j _ ne
    simp [fee, pick, Ne.symm ne]

theorem level_sum (x c l : ℕ) :
    tot (B.level x c l) weight =
      tot B.marks (fun z => if z.k = B.scale c l then B.due x z else 0) := by
  unfold level
  rw [Double.sumMap]
  simp only [B.weight_eq]
  rw [Cross.swap]
  exact tot_congr (fun _ h => B.cell_sum _ _ _ h)

theorem J_pos : 0 < B.J := Nat.mul_pos (by decide) B.gp

theorem scales_iff {k c l : ℕ} (hc : c < B.J) :
    k = B.scale c l ↔ k % B.J = c ∧ k / B.J = l := by
  unfold scale
  constructor
  · rintro rfl
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.add_mul_div_left _ _ B.J_pos,
      Nat.div_eq_of_lt hc, Nat.zero_add]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact (Nat.mod_add_div _ _).symm

theorem chain_sum (x c : ℕ) (hc : c < B.J) :
    takeCost (B.chain x c) =
      tot B.marks (fun z => if z.k % B.J = c then B.due x z else 0) := by
  change tot (List.range (B.F.K+1)) (fun l => tot (B.level x c l) weight) = _
  simp only [B.level_sum]
  rw [Cross.swap]
  apply tot_congr
  intro z hz
  have d : z.k / B.J < B.F.K+1 :=
    Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (B.valid z hz).scale)
  rw [tot_at List.nodup_range (List.mem_range.mpr d)]
  · simp [B.scales_iff hc]
  · intro l _ ne
    simp [B.scales_iff hc, Ne.symm ne]

theorem enumerate (x : ℕ) :
    tot B.marks (fun z => hit (B.ph z) (B.F.b z.k) x) =
      tot (List.range B.J) (fun c => takeCost (B.chain x c)) := by
  have hs : tot (List.range B.J) (fun c => takeCost (B.chain x c)) =
      tot (List.range B.J) (fun c => tot B.marks
        (fun z => if z.k % B.J = c then B.due x z else 0)) :=
    tot_congr (fun c hc => B.chain_sum x c (List.mem_range.mp hc))
  rw [hs, Cross.swap]
  apply tot_congr
  intro z _
  rw [tot_at List.nodup_range (List.mem_range.mpr (Nat.mod_lt z.k B.J_pos))]
  · rw [ite_eq_left rfl]; rfl
  · intro c _ ne
    exact ite_eq_right (Ne.symm ne)

def row : Row (Mark X) ℕ ℕ X ℝ where
  xs := B.F.xs
  marks := B.marks
  mass z := B.F.b z.k
  ph := B.ph
  classes := List.range B.J
  length := B.p.P.c.length
  run := B.chain

theorem classes_count :
    tot (List.range B.J) (fun _ => (1:ℝ)) = 512*(B.g:ℝ) := by
  have h (n : ℕ) : tot (List.range n) (fun _ => (1:ℝ)) = (n:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, Double.snoc, ih]; simp
  rw [h]
  unfold J
  push_cast
  rfl

theorem certified : Certified theta (B.g:ℝ) B.row :=
  ⟨B.F.nonempty, fun z _ => (B.F.b_pos z.k).le, fun _ h => B.rot h, B.classes_count,
   fun _ hx c _ => B.realized hx c, fun x _ => B.enumerate x⟩

theorem bound : tot B.marks (fun z => B.F.b z.k) ≤
    2^114 * (B.g:ℝ) * B.p.P.c.length := by
  have h := B.certified
  exact Double.rowBound B.row.xs h.nonempty B.row.marks B.row.mass B.row.ph h.pos h.rot
    B.row.classes h.count (show (2:ℝ)^72*theta = 1 by unfold theta; ring)
    B.row.run h.ok h.enumerate

#print axioms enumerate
#print axioms certified
#print axioms bound
end Board

/- Finite-step front end. Use [2i,2i+1] for holding the old price and
passing to the new depth at the right endpoint. Pay the original step
on [2i+1,2i+2], including the possibility of assigned length zero.
Index i corresponds to depth i+1, with the last step the tail. -/
structure Steps where
  n : ℕ
  len : ℕ → ℝ
  nonneg : ∀ i, i < n → 0 ≤ len i

namespace Steps
variable (S : Steps)
def pre (i : ℕ) : ℝ := 2*i
def birth (i : ℕ) := pre i + 1
def stop (i : ℕ) := pre i + 2
def portion (i : ℕ) (x : ℝ) := min 1 (max 0 (x-birth i))
def value (x : ℝ) := tot (List.range S.n) (fun i => S.len i * portion i x)
def length := tot (List.range S.n) S.len

theorem before {i : ℕ} {x : ℝ} (h : x ≤ birth i) : portion i x = 0 := by
  rw [portion, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

theorem after {i : ℕ} {x : ℝ} (h : stop i ≤ x) : portion i x = 1 := by
  unfold portion
  apply min_eq_left
  apply le_max_of_le_right
  unfold stop at h
  unfold birth
  linarith

theorem on_step {i : ℕ} {x : ℝ} (l : birth i ≤ x) (r : x ≤ stop i) :
    portion i x = x - birth i := by
  unfold portion
  rw [max_eq_right (sub_nonneg.mpr l)]
  apply min_eq_right
  unfold stop at r
  unfold birth
  linarith

theorem cont : Continuous S.value := by
  have aux (zs : List ℕ) : Continuous (fun x => tot zs (fun i => S.len i * portion i x)) := by
    induction zs with
    | nil => exact continuous_const
    | cons i zs ih =>
      have hp : Continuous (portion i) :=
        continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))
      exact (hp.const_mul (S.len i)).add ih
  exact aux _

def clock : Clock where
  s := S.value
  length := S.length
  cont := S.cont
  mono := by
    intro x y h
    apply Cross.mono
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (max_le_max le_rfl (by linarith)))
      (S.nonneg i (List.mem_range.mp hi))
  lower := by
    intro x
    apply Double.sumPositive
    intro i hi
    exact mul_nonneg (S.nonneg i (List.mem_range.mp hi))
      (le_min zero_le_one (le_max_left _ _))
  upper := by
    intro x
    apply Cross.mono
    intro i hi
    exact mul_le_of_le_one_right (S.nonneg i (List.mem_range.mp hi)) (min_le_left _ _)

theorem same_portion {i j : ℕ} {x y : ℝ} (ne : j ≠ i)
    (l : pre i ≤ x) (xy : x ≤ y) (r : y ≤ stop i) : portion j x = portion j y := by
  rcases lt_or_gt_of_ne ne with h | h
  · have le : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    have hj : stop j ≤ x := by unfold stop pre at *; linarith
    rw [after hj, after (hj.trans xy)]
  · have le : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have hj : y ≤ birth j := by unfold birth stop pre at *; linarith
    rw [before hj, before (xy.trans hj)]

theorem holding {i : ℕ} {x y : ℝ} (l : pre i ≤ x) (xy : x ≤ y) (r : y ≤ birth i) :
    S.value x = S.value y := by
  apply Board.tot_congr
  intro j _
  by_cases e : j = i
  · subst j
    rw [before r, before (xy.trans r)]
  · rw [same_portion e l xy (by unfold birth stop at *; linarith)]

theorem at_birth (i : ℕ) : S.value (pre i) = S.value (birth i) :=
  S.holding le_rfl (by unfold birth; linarith) le_rfl

theorem step_cost {i : ℕ} (hi : i < S.n) {x y : ℝ}
    (l : birth i ≤ x) (xy : x ≤ y) (r : y ≤ stop i) :
    S.value y - S.value x = S.len i * (y-x) := by
  unfold value
  rw [← Double.subTotal, Board.tot_at List.nodup_range (List.mem_range.mpr hi)]
  · rw [on_step (l.trans xy) r, on_step l (xy.trans r)]
    ring
  · intro j _ ne
    rw [same_portion ne (by unfold birth at l; linarith) xy r, sub_self]

theorem zero_separated (F : Family) {i : ℕ} (hi : i < S.n) (hz : S.len i = 0) :
    let P := F.stretch S.clock (pre S.n)
    0 < P.time (stop i) - P.time (birth i) ∧
      P.time (stop i) - P.time (birth i) = P.δ * (stop i - birth i) := by
  have e : birth i < stop i := by unfold birth stop; linarith
  apply (F.stretch S.clock (pre S.n)).zero_step e
  have h := S.step_cost hi le_rfl e.le le_rfl
  rw [hz,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

def depth (x : ℝ) : ℕ := if pre S.n < x then 0 else ⌊(x+1)/2⌋₊

theorem old_depth (i : ℕ) : S.depth (pre i) < i+1 := by
  unfold depth
  split
  · omega
  · rw [Nat.floor_lt (by unfold pre; positivity)]
    unfold pre
    push_cast
    linarith

theorem deep {i : ℕ} {x : ℝ} (h : birth i ≤ x) (r : x ≤ pre S.n) :
    i+1 ≤ S.depth x := by
  rw [depth, ite_eq_right (not_lt.mpr r)]
  apply Nat.le_floor
  unfold birth pre at h
  push_cast
  linarith

theorem full_depth {i : ℕ} (hi : i < S.n) {x : ℝ}
    (l : birth i ≤ x) (r : x ≤ stop i) : S.depth x = i+1 := by
  have hn : (i:ℝ)+1 ≤ S.n := by exact_mod_cast hi
  have h : x ≤ pre S.n := by unfold stop pre at *; linarith
  apply le_antisymm _ (S.deep l h)
  rw [depth, ite_eq_right (not_lt.mpr h)]
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt (by unfold birth pre at l; linarith [Nat.cast_nonneg (α := ℝ) i])]
  unfold stop pre at r
  push_cast
  linarith

#print axioms zero_separated
#print axioms full_depth

/-- Unstretched data on the finite list of steps. A depth change needs
only equality on older projections. The exterior prices are held fixed
at depth zero. No motion estimate on a multi-step interval is assumed. -/
structure Walk (X : Type) (s : Steps) where
  z : ℝ → X
  N : ℕ → X → X → ℝ
  D : ℕ → X → X → ℝ
  refl : ∀ r a, D r a a = 0
  sym : ∀ r a b, D r a b = D r b a
  tri : ∀ r a b c, D r a c ≤ D r a b + D r b c
  proj : ∀ r t, r ≤ t → ∀ a b, D r a b ≤ D t a b
  symN : ∀ r a b, N r a b = N r b a
  triN : ∀ r a b c, N r a c ≤ N r a b + N r b c
  lower : ∀ r a b, N r a b ≤ 5*D r a b
  upper : ∀ r a b, D r a b ≤ 3*N r a b
  first : ∀ x, x ≤ 0 → z x = z 0
  last : ∀ x, pre s.n ≤ x → z x = z (pre s.n)
  hold : ∀ i, i < s.n → ∀ r x y, pre i ≤ x → x ≤ y → y ≤ birth i →
    r ≤ s.depth x → N r (z x) (z y) = 0
  step : ∀ i, i < s.n → ∀ r x y, birth i ≤ x → x ≤ y → y ≤ stop i →
    r ≤ i+1 → N r (z x) (z y) ≤ s.len i * (y-x)

namespace Walk
variable {S} (W : Walk X S)

def Covers (a b : ℝ) := ∀ (r : ℕ) (x y : ℝ), a ≤ x → x ≤ y → y ≤ b →
  (∀ t, x ≤ t → t ≤ y → r ≤ S.depth t) →
  W.N r (W.z x) (W.z y) ≤ S.value y - S.value x

theorem glue {a b c : ℝ} (l : W.Covers a b) (r : W.Covers b c) : W.Covers a c := by
  intro d x y ax xy yc deep
  by_cases yb : y ≤ b
  · exact l d x y ax xy yb deep
  by_cases bx : b ≤ x
  · exact r d x y bx xy yc deep
  have xb := le_of_not_ge bx
  have by' := le_of_not_ge yb
  have L := l d x b ax xb le_rfl (fun t p q => deep t p (q.trans by'))
  have R := r d b y le_rfl by' yc (fun t p q => deep t (xb.trans p) q)
  exact (W.triN d _ (W.z b) _).trans (by linarith)

theorem flat_bound (r : ℕ) {x y : ℝ} (xy : x ≤ y) (eq : W.z x = W.z y) :
    W.N r (W.z x) (W.z y) ≤ S.value y - S.value x := by
  have h := W.lower r (W.z y) (W.z y)
  rw [eq]
  rw [W.refl, mul_zero] at h
  exact h.trans (sub_nonneg.mpr (S.clock.mono xy))

theorem cover (n : ℕ) (hn : n ≤ S.n) : W.Covers 0 (pre n) := by
  induction n with
  | zero =>
    intro r x y hx xy hy _
    simp [pre] at hy
    exact W.flat_bound r xy (congrArg W.z (by linarith))
  | succ i ih =>
    have a : W.Covers (pre i) (birth i) := by
      intro r x y l xy h deep
      rw [W.hold i hn r x y l xy h (deep x le_rfl xy), S.holding l xy h, sub_self]
    have b : W.Covers (birth i) (pre (i+1)) := by
      intro r x y l xy h deep
      have e : y ≤ stop i := by unfold pre at h; unfold stop pre; push_cast at h; linarith
      have d := deep x le_rfl xy
      rw [S.full_depth hn l (xy.trans e)] at d
      rw [S.step_cost hn l xy e]
      exact W.step i hn r x y l xy e d
    exact W.glue (ih (by omega)) (W.glue a b)

theorem motion (r : ℕ) (x y : ℝ) (xy : x ≤ y)
    (deep : ∀ t, x ≤ t → t ≤ y → r ≤ S.depth t) :
    W.N r (W.z x) (W.z y) ≤ S.value y - S.value x := by
  have l : W.Covers x 0 := by
    intro d a b _ ab h _
    exact W.flat_bound d ab ((W.first a (ab.trans h)).trans (W.first b h).symm)
  have h : W.Covers (pre S.n) y := by
    intro d a b p ab _ _
    exact W.flat_bound d ab ((W.last a p).trans (W.last b (p.trans ab)).symm)
  exact W.glue l (W.glue (W.cover _ le_rfl) h) r x y le_rfl xy le_rfl deep

def path (F : Family) : Path X where
  P := F.stretch S.clock (pre S.n)
  z := W.z
  depth := S.depth
  N := W.N
  D := W.D
  refl := W.refl
  sym := W.sym
  tri := W.tri
  proj := W.proj
  symN := W.symN
  triN := W.triN
  lower := W.lower
  upper := W.upper
  motion := W.motion

#print axioms motion
end Walk

/-- Visit assumptions stated at the actual birth, before adding an
earlier point to the span. The endpoint gap and gain are the paper's
local inputs, and the two witnesses are already ordered in time. -/
structure Witness (W : Walk X S) (F : Family) (m : Mark X) : Prop where
  scale : m.k ≤ F.K
  index : ∃ i, m.birth = i+1 ∧ m.pre = pre i ∧ birth i ≤ m.firstTime ∧
    S.value m.secondTime - S.value (birth i) ≤ F.H * F.b m.k
  order : m.firstTime ≤ m.secondTime
  inside : m.secondTime ≤ pre S.n
  first : W.N m.birth m.first (W.z m.firstTime) ≤ F.b m.k / 2^84
  second : W.N m.birth m.second (W.z m.secondTime) ≤ F.b m.k / 2^84
  gap : 2*F.b m.k < 5*W.N m.birth m.first m.second
  diameter : W.N m.birth m.first m.second ≤ 64*F.b m.k
  gain : F.b m.k ≤ 26624*(W.D m.birth m.first m.second -
    W.D (m.birth-1) m.first m.second)

variable {S} {W : Walk X S}
theorem Witness.data (h : S.Witness W F m) : VisitData (W.path F) F m := by
  obtain ⟨i,e,l,r,_⟩ := h.index
  refine ⟨h.scale, ?_, ?_, h.order, ?_, h.first, h.second, h.gap, h.diameter, h.gain⟩
  · rw [e,l]
    exact S.old_depth i
  · rw [l]; unfold birth at r; linarith
  · intro y ly yr
    rw [e]
    exact S.deep (r.trans ly) (yr.trans h.inside)

def assemble (F : Family) (W : Walk X S) (g : ℕ) (gp : 0 < g)
    (resolution : 2^84 * (16*F.H) ≤ (2:ℝ)^(512*g))
    (ms : List (Mark X)) (nd : ms.Nodup) (ok : ∀ z ∈ ms, S.Witness W F z)
    (sep : ∀ z ∈ ms, ∀ y ∈ ms, z ≠ y → z.k = y.k →
      theta * F.b z.k < W.N (min z.birth y.birth) z.marked y.marked) : Board X where
  p := W.path F
  F := F
  g := g
  gp := gp
  resolution := resolution
  marks := ms
  nd := nd
  valid := fun z hz => (ok z hz).data
  start := by
    intro z hz
    obtain ⟨i,_,e,_,_⟩ := (ok z hz).index
    rw [e]; unfold pre; positivity
  T := pre S.n
  stretched := rfl
  duration := by
    intro z hz
    obtain ⟨i,_,e,_,_⟩ := (ok z hz).index
    rw [e]
    exact (sub_le_self _ (by unfold pre; positivity)).trans (ok z hz).inside
  budget := by
    intro z hz
    obtain ⟨i,_,e,_,h⟩ := (ok z hz).index
    change S.value z.secondTime - S.value z.pre ≤ _
    rw [e,S.at_birth]
    exact h
  sep := sep

#print axioms assemble
end Steps

/-- The round estimates D ≤ 2^(12g), H = D² suffice for J bisections. -/
theorem resolution_of_round {g : ℕ} (hg : 0 < g) {D : ℝ} (hd : 0 ≤ D)
    (hD : D ≤ 2^(12*g)) (hH : F.H = D^2) :
    2^84 * (16*F.H) ≤ (2:ℝ)^(512*g) := by
  have a := pow_le_pow_left₀ hd hD 2
  rw [hH]
  calc
    _ ≤ 2^84 * (16*((2:ℝ)^(12*g))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by norm_num)) (by positivity)
    _ = (2:ℝ)^(84+(4+12*g*2)) := by
      rw [pow_add, pow_add, pow_mul (2:ℝ) (12*g) 2]
      norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- Wrapper for an arbitrary collection of rows at a common round.
The bill counts the chosen (mark,row) pairs, with their dyadic scales. -/
theorem double_visits (bs : List (Board X)) (g : ℕ) (same : ∀ B ∈ bs, B.g = g) :
    tot bs (fun B => tot B.marks (fun z => B.F.b z.k)) ≤
      2^116 * (g:ℝ) * tot bs (fun B => B.p.P.c.length) := by
  have certified : ∀ r ∈ bs.map Board.row, Certified theta (g:ℝ) r := by
    intro r hr
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hr
    rw [← same B hB]
    exact B.certified
  have h := Double.rows _ (show (2:ℝ)^72 * theta = 1 by unfold theta; ring) certified
  rw [Double.sumMap, Double.sumMap] at h
  have nonneg : 0 ≤ tot bs (fun B => B.p.P.c.length) :=
    Double.sumPositive _ _ (fun B _ => (B.p.P.c.lower 0).trans (B.p.P.c.upper 0))
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 114 ≤ 116))
      (Nat.cast_nonneg _)) nonneg)

#print axioms Family.hit_grid
#print axioms resolution_of_round
#print axioms double_visits
end ShiftGeom
end
