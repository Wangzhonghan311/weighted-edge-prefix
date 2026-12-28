import Spec
import RadiusGeom
import Mathlib.Algebra.BigOperators.Fin
import Engine
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The first, shared grid of § "Endpoints crossing in different rounds".
A finite family uses dyadic scales β * 2^n measured from a common bottom
scale β. One atomic tick has length β/(2^115 g²). We allocate 128 g
residues per tick and prove injectivity from the last radius. -/
noncomputable section
namespace GridGeom
open Cross
set_option maxHeartbeats 900000

def G (t : ℕ) := Nat.clog 2 t + 2
def D (t : ℕ) : ℝ := 2^30 * (t : ℝ)^4
def K (t : ℕ) : ℝ := (D t)^4
def dy (β : ℝ) (n : ℕ) := β * 2^n
def cost (t : ℕ) : ℝ := 2^115 * (G t : ℝ) * G t
def mesh (t : ℕ) (b : ℝ) := b / cost t

section Dyadic
variable {t n m : ℕ} {β b r : ℝ}

theorem g3 (ht : 2 ≤ t) : 3 ≤ G t := by
  have := Nat.clog_pos (b := 2) (by decide) ht
  unfold G
  omega

theorem bigD (ht : 2 ≤ t) : 1024 ≤ D t := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have h4 := one_le_pow₀ h (n := 4)
  unfold D
  linarith

theorem bigK (ht : 2 ≤ t) : 4*D t + 1024 ≤ K t := by
  have d := bigD ht
  have sq : 4*D t + 1024 ≤ D t ^ 2 := by nlinarith
  unfold K
  exact sq.trans (pow_le_pow_right₀ (by linarith : 1 ≤ D t) (by decide))

theorem upperK (ht : 2 ≤ t) : K t ≤ (2:ℝ)^(48*G t) := by
  have qt := Nat.clog_pos (b := 2) (by decide) ht
  have h : (t : ℝ) ≤ (2:ℝ)^(Nat.clog 2 t) := by
    exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) t
  have d : D t ≤ (2:ℝ)^(12*G t) := by
    calc
      _ ≤ (2:ℝ)^30 * ((2:ℝ)^(Nat.clog 2 t))^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 4) (by positivity)
      _ = (2:ℝ)^(30+Nat.clog 2 t*4) := by rw [pow_add,pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold G; omega)
  calc
    K t ≤ ((2:ℝ)^(12*G t))^4 :=
      pow_le_pow_left₀ (by unfold D; positivity) d 4
    _ = _ := by rw [← pow_mul, show 12*G t*4 = 48*G t by omega]

theorem dy_pos (hβ : 0 < β) (n : ℕ) : 0 < dy β n := by unfold dy; positivity

theorem dy_inj (hβ : 0 < β) (h : dy β n = dy β m) : n = m :=
  (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
    (mul_left_cancel₀ hβ.ne' h)

theorem mesh_pos (ht : 2 ≤ t) (hb : 0 < b) : 0 < mesh t b := by
  have hg : 0 < G t := lt_of_lt_of_le (by decide) (g3 ht)
  unfold mesh cost
  positivity

theorem mesh_id (ht : 2 ≤ t) (b : ℝ) : cost t * mesh t b = b := by
  have hg : 0 < G t := lt_of_lt_of_le (by decide) (g3 ht)
  exact mul_div_cancel₀ _ (show cost t ≠ 0 by unfold cost; positivity)

theorem twice_mesh (ht : 2 ≤ t) (hb : 0 < b) : 2 * mesh t b ≤ b := by
  have h : (3:ℝ) ≤ G t := by exact_mod_cast g3 ht
  have hc : 2 ≤ cost t := by unfold cost; nlinarith
  exact (mul_le_mul_of_nonneg_right hc (mesh_pos ht hb).le).trans_eq (mesh_id ht b)

/-- Equivalent to ε b/(2g²) ≤ r ≤ 4 K b, with ε = 2^(-112).
This common window works for the medium and mixed cases. -/
def Window (t : ℕ) (r b : ℝ) : Prop :=
  b ≤ (2:ℝ)^113 * (G t : ℝ)^2 * r ∧ r ≤ 4 * K t * b

theorem ratio_lt (ht : 2 ≤ t) :
    (2:ℝ)^113 * (G t : ℝ)^2 * (4 * K t) < 2^(128*G t) := by
  have hg : (G t : ℝ) ≤ (2:ℝ)^(G t) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := G t)).le
  have hg3 := g3 ht
  calc
    _ ≤ (2:ℝ)^113 * ((2:ℝ)^(G t))^2 * (4 * (2:ℝ)^(48*G t)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg 2) (by positivity))
        (mul_le_mul_of_nonneg_left (upperK ht) (by norm_num))
        (by unfold K; positivity) (by positivity)
    _ = (2:ℝ)^(113 + G t*2 + (2+48*G t)) := by
      rw [pow_add _ (113+_), pow_add _ 113, pow_mul _ (G t) 2, pow_add _ 2]
      norm_num
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by omega)

theorem span (ht : 2 ≤ t) (hβ : 0 < β)
    (hn : Window t r (dy β n)) (hm : Window t r (dy β m)) :
    n < m + 128*G t := by
  have h : dy β n < dy β (m + 128*G t) := by
    calc
      _ ≤ _ := hn.1
      _ ≤ (2:ℝ)^113 * (G t : ℝ)^2 * (4 * K t * dy β m) :=
        mul_le_mul_of_nonneg_left hm.2 (by positivity)
      _ < dy β (m + 128*G t) := by
        rw [← mul_assoc, show dy β (m + 128*G t) = 2^(128*G t) * dy β m by
          unfold dy; rw [pow_add]; ring]
        exact mul_lt_mul_of_pos_right (ratio_lt ht) (dy_pos hβ _)
  by_contra! bad
  exact h.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) bad) hβ.le)

/-- A point of a fixed row needs only these residues, independent of the
number of early rounds or the total number of scales. -/
theorem slot_unique (ht : 2 ≤ t) (hβ : 0 < β)
    (hn : Window t r (dy β n)) (hm : Window t r (dy β m))
    (he : n % (128*G t) = m % (128*G t)) : n = m := by
  have a := span ht hβ hn hm
  have b' := span ht hβ hm hn
  let N := 128 * G t
  change n < m + N at a
  change m < n + N at b'
  change n % N = m % N at he
  have q := Nat.mod_add_div n N
  have s := Nat.mod_add_div m N
  rcases lt_trichotomy (n / N) (m / N) with h | h | h
  · have u := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at u
    omega
  · rw [h] at q
    omega
  · have u := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at u
    omega

#print axioms slot_unique
end Dyadic

section Sums
variable {A B : Type}

theorem total_append (xs ys : List A) (f : A → ℝ) :
    tot (xs ++ ys) f = tot xs f + tot ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, cons, ih, add_assoc]

theorem total_flat (xs : List A) (p : A → List B) (f : B → ℝ) :
    tot (xs.flatMap p) f = tot xs (fun x => tot (p x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, total_append, cons, ih]

theorem total_map (xs : List A) (p : A → B) (f : B → ℝ) :
    tot (xs.map p) f = tot xs (fun x => f (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, cons, cons, ih]

theorem total_const (xs : List A) (c : ℝ) :
    tot xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [cons, ih, List.length_cons, Nat.cast_succ]; ring

theorem total_one (xs : List A) (nd : xs.Nodup) (x : A) (hx : x ∈ xs)
    (f : A → ℝ) (off : ∀ y ∈ xs, y ≠ x → f y = 0) : tot xs f = f x := by
  induction xs with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [cons]
    rcases List.mem_cons.mp hx with rfl | h
    · rw [Cross.zero l (fun y hy => off y (by simp [hy]) (by rintro rfl; exact nd.1 hy)), add_zero]
    · rw [off a (by simp) (by rintro rfl; exact nd.1 h), zero_add]
      exact ih nd.2 h (fun y hy => off y (by simp [hy]))

theorem total_block (s d N : ℕ) (fit : s+d ≤ N) (c : ℝ) :
    tot (List.range N) (fun i => if s ≤ i ∧ i < s+d then c else 0) = d * c := by
  have ht : ∀ k, tot (List.range (s+k))
      (fun i => if s ≤ i ∧ i < s+d then c else 0) = (min k d : ℕ) * c := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.zero_min, Nat.cast_zero, zero_mul]
      apply Cross.zero
      intro i hi
      exact ite_eq_right (by have := List.mem_range.mp hi; omega)
    | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, total_append, ih, cons, nil, add_zero]
      split
      · rw [show min k d = k by omega, show min (k+1) d = k+1 by omega,
          Nat.cast_succ]; ring
      · rw [show min k d = d by omega, show min (k+1) d = d by omega, add_zero]
  specialize ht (N-s)
  rw [show s+(N-s) = N by omega, show min (N-s) d = d by omega] at ht
  exact ht
end Sums

variable {H : Type}

/-- The provisional key has no witness identifier. The late round is fixed. -/
structure Event (H : Type) where
  row : H
  n : ℕ
  early : ℕ
  cell : ℕ
  deriving DecidableEq

structure Atom (H : Type) where
  row : H
  tick : ℕ
  slot : ℕ

structure Witness (H : Type) where
  row : H
  n : ℕ
  early : ℕ
  u : ℝ
  old : ℕ → ℝ
  dist : ℝ
  delay : ℕ → ℝ
  score : ℝ

structure Data (H : Type) where
  rows : List H
  len : H → ℝ
  radius : H → ℝ → ℕ → ℝ
  T : ℕ → ℕ
  j : ℕ
  base : ℝ
  source : List (Witness H)

def Event.start (e : Event H) := e.cell * 2^e.n
def Event.stop (e : Event H) := e.start + 2^e.n

namespace Data
variable (p : Data H)
def t := p.T p.j
def g := G p.t
def N := 128*p.g
def unit := mesh p.t p.base
def B (n : ℕ) := dy p.base n
def width (n : ℕ) := mesh p.t (p.B n)
def count (h : H) := ⌊p.len h / p.unit⌋₊
def point (a : Atom H) : ℝ := ((a.tick : ℝ)+1) * p.unit
def right (e : Event H) : ℝ := ((e.cell : ℝ)+1) * p.width e.n
def label (w : Witness H) : Event H :=
  ⟨w.row, w.n, w.early, ⌈w.u / p.width w.n⌉₊⟩
open scoped Classical in
def events := (p.source.map p.label).dedup
def slotsAt (h : H) (i : ℕ) := (List.range p.N).map (Atom.mk h i)
def rowAtoms (h : H) := (List.range (p.count h)).flatMap (p.slotsAt h)
def atoms := p.rows.flatMap p.rowAtoms
def reads (a : Atom H) := p.radius a.row (p.point a)
def fits (a : Atom H) (n : ℕ) : Prop :=
  Window p.t (p.reads a p.j) (p.B n) ∧ n % p.N = a.slot
open scoped Classical in
def exponent (a : Atom H) := if h : ∃ n, p.fits a n then h.choose else 0
def covers (e : Event H) (a : Atom H) : Prop :=
  a.row = e.row ∧ e.start ≤ a.tick ∧ a.tick < e.stop ∧ a.slot = e.n % p.N
open scoped Classical in
def debit (e : Event H) (a : Atom H) := if p.covers e a then p.unit else 0

def ledger : Ledger (Event H) (Atom H) ℝ where
  early := Event.early
  b e := p.B e.n
  debit := p.debit
  budget _ := p.unit
  read := p.reads
  scale a := p.B (p.exponent a)
  D k := D (p.T k)
  K k := K (p.T k)
  late := p.j

def layout : Grid.Layout (Event H) (Atom H) H ℝ where
  row := Event.row
  atRow := Atom.row
  right := p.right
  width a := p.width (p.exponent a)
  point := p.point
  len _ := p.unit

theorem mem_events {e : Event H} : e ∈ p.events ↔ ∃ w ∈ p.source, p.label w = e := by
  simp [events]

theorem width_eq (n : ℕ) : p.width n = (2:ℝ)^n * p.unit := by
  unfold width unit mesh B dy
  ring

theorem right_eq (e : Event H) : p.right e = e.stop * p.unit := by
  unfold right Event.stop Event.start
  rw [width_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem left_eq (e : Event H) :
    p.right e - p.width e.n = e.start * p.unit := by
  rw [right_eq, width_eq, Event.stop, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem interval {e : Event H} {a : Atom H} (h : p.covers e a) (hu : 0 < p.unit) :
    p.right e - p.width e.n < p.point a ∧ p.point a ≤ p.right e := by
  unfold point
  rw [left_eq, right_eq, ← Nat.cast_succ]
  exact ⟨mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le h.2.1) hu,
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h.2.2.1) hu.le⟩

theorem exact_payment (e : Event H) (hr : e.row ∈ p.rows) (nd : p.rows.Nodup)
    (hn : 0 < p.N) (fit : e.stop ≤ p.count e.row) :
    tot p.atoms (p.debit e) = p.width e.n := by
  unfold atoms
  rw [total_flat, total_one _ nd e.row hr]
  · unfold rowAtoms
    rw [total_flat, width_eq, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow,
      ← total_block e.start (2^e.n) (p.count e.row) fit p.unit]
    congr 1
    funext i
    unfold slotsAt
    rw [total_map, total_one _ (List.nodup_range) (e.n % p.N)
      (List.mem_range.mpr (Nat.mod_lt _ hn))]
    · simp [debit, covers, Event.stop]
    · intro k _ hk
      exact ite_eq_right (fun h => hk h.2.2.2)
  · intro h _ hne
    apply Cross.zero
    intro a ha
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact ite_eq_right (fun hc => hne hc.1)

theorem budget_eq (h : H) :
    tot (p.rowAtoms h) p.ledger.budget = (p.count h : ℝ) * p.unit * p.N := by
  change tot _ (fun _ => p.unit) = _
  rw [total_const]
  have size : (p.rowAtoms h).length = p.count h * p.N := by
    suffices ∀ l : List ℕ, (l.flatMap (p.slotsAt h)).length = l.length * p.N by
      simpa [rowAtoms] using this (List.range (p.count h))
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp [slotsAt, add_comm]
  rw [size, Nat.cast_mul]
  ring


/-- The threshold at rank k, multiplied by the scale. -/
def threshold (k : ℕ) (b : ℝ) : ℝ :=
  (b / 2^112) * (1 - 1 / (G k : ℝ))

theorem threshold_le {b : ℝ} (hb : 0 < b) (k : ℕ) : threshold k b ≤ b := by
  have h : 1 - 1 / (G k : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ b / 2^112 by positivity)).trans (by linarith)

theorem shrink {t : ℕ} (ht : 2 ≤ t) : G (t/2) + 1 ≤ G t := by
  have q := Nat.clog_pos (b := 2) (by decide) ht
  have h := Nat.le_pow_clog (b := 2) (by decide) t
  have e : (2:ℕ)^(Nat.clog 2 t) = 2^(Nat.clog 2 t - 1)*2 := by
    rw [← Nat.pow_succ, show (Nat.clog 2 t - 1).succ = Nat.clog 2 t by omega]
  rw [e] at h
  have hq : Nat.clog 2 (t/2) ≤ Nat.clog 2 t - 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  unfold G
  omega

theorem gap {t : ℕ} (ht : 2 ≤ t) {b : ℝ} (hb : 0 < b) :
    8 * mesh t b + threshold (t/2) b ≤ threshold t b := by
  have hi : (0:ℝ) < G (t/2) := by unfold G; positivity
  have hj : (0:ℝ) < G t := by unfold G; positivity
  have hs : (G (t/2) : ℝ) + 1 ≤ G t := by exact_mod_cast shrink ht
  have h : 1 / ((G t : ℝ)*G t) + 1 / (G t : ℝ) ≤ 1 / (G (t/2) : ℝ) := by
    field_simp
    nlinarith
  have z := mul_le_mul_of_nonneg_left h (show 0 ≤ b / 2^112 by positivity)
  have id : 8 * mesh t b = b / 2^112 * (1 / ((G t : ℝ)*G t)) := by
    unfold mesh cost
    field_simp
    ring
  rw [id]
  unfold threshold
  linarith only [z]

/-- Point data at an original witness, before constructing any grid. -/
structure Origin (w : Witness H) : Prop where
  row : w.row ∈ p.rows
  time : 0 ≤ w.u
  room : w.u + 2*p.width w.n ≤ p.len w.row
  earlier : w.early < p.j
  high : K (p.T w.early) * p.B w.n < w.old w.early
  low : ∀ k, w.early < k → k ≤ p.j → w.old k ≤ 193*p.B w.n
  prior : threshold p.t (p.B w.n) ≤ w.old p.j
  score : w.score ≤ threshold (p.t/2) (p.B w.n)
  passed : ∀ k, w.early ≤ k → k ≤ p.j →
    Check.Pass (D (p.T k)) (K (p.T k)) (w.old k)
      (p.radius w.row w.u k) w.dist (w.delay k) w.score

/-- Adjusted coordinate and its two variation inequalities. Only positions
from u to the right end of the chosen cell are needed. -/
structure Paths (W : ℝ) : Prop where
  base : 0 < p.base
  rank : ∀ k, 2 ≤ p.T k
  nd : p.rows.Nodup
  nonneg : ∀ h ∈ p.rows, 0 ≤ p.len h
  length : tot p.rows p.len ≤ 32*W
  source : ∀ w ∈ p.source, p.Origin w
  weighted : ∀ h ∈ p.rows, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ p.len h →
    ∀ k ≤ p.j, |p.radius h v k - p.radius h u k| ≤ D (p.T k) * (v-u)
  last : ∀ h ∈ p.rows, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ p.len h →
    |p.radius h v p.j - p.radius h u p.j| ≤ v-u

variable {p} {W : ℝ} {w : Witness H} {a : Atom H}

theorem Paths.bpos (h : p.Paths W) (n : ℕ) : 0 < p.B n := dy_pos h.base _
theorem Paths.upos (h : p.Paths W) : 0 < p.unit := mesh_pos (h.rank p.j) h.base
theorem Paths.wpos (h : p.Paths W) (n : ℕ) : 0 < p.width n :=
  mesh_pos (h.rank p.j) (h.bpos n)
theorem Paths.npos (h : p.Paths W) : 0 < p.N :=
  Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (g3 (h.rank p.j)))

theorem Paths.dpos (h : p.Paths W) (k : ℕ) : 0 ≤ D (p.T k) :=
  le_trans (by norm_num) (bigD (h.rank k))

theorem placement (h : p.Paths W) (s : p.Origin w) :
    w.u + p.width w.n ≤ p.right (p.label w) ∧
    p.right (p.label w) ≤ w.u + 2*p.width w.n := by
  have pos := h.wpos w.n
  have lo := (div_le_iff₀ pos).mp (Nat.le_ceil (w.u / p.width w.n))
  have hi := Nat.ceil_lt_add_one (div_nonneg s.time pos.le)
  have up := mul_lt_mul_of_pos_right hi pos
  rw [add_mul, div_mul_cancel₀ _ pos.ne'] at up
  unfold right label
  dsimp only
  constructor <;> linarith only [lo, up]

theorem fit_row (h : p.Paths W) (s : p.Origin w) :
    (p.label w).stop ≤ p.count w.row := by
  apply Nat.le_floor
  apply (le_div_iff₀ h.upos).mpr
  rw [← right_eq]
  exact (placement h s).2.trans s.room

theorem nearby (h : p.Paths W) (s : p.Origin w) (c : p.covers (p.label w) a) :
    w.u ≤ p.point a ∧ p.point a - w.u ≤ 2*p.width w.n ∧ p.point a ≤ p.len w.row := by
  obtain ⟨lo,hi⟩ := placement h s
  obtain ⟨left,right⟩ := p.interval c h.upos
  change p.right (p.label w) - p.width w.n < p.point a at left
  exact ⟨by linarith only [lo,left], by linarith only [hi,right], right.trans (hi.trans s.room)⟩

theorem trace (h : p.Paths W) (s : p.Origin w) (c : p.covers (p.label w) a) :
    Grid.Trace (fun k => D (p.T k)) (fun k => K (p.T k)) (p.reads a)
      (p.B w.n) w.early p.j := by
  obtain ⟨lo,hi,fit⟩ := nearby h s c
  have row : a.row = w.row := c.1
  refine ⟨s.earlier, ?_⟩
  intro k ik kj
  have d := abs_le.mp (h.weighted _ s.row _ _ s.time lo fit k kj)
  refine ⟨w.old k,p.radius w.row w.u k,w.dist,w.delay k,w.score,s.passed k ik kj,
    s.score.trans (threshold_le (h.bpos _) _),?_,fun lt => s.low k lt kj,
    p.point a - w.u,hi.trans (twice_mesh (h.rank p.j) (h.bpos w.n)),?_⟩
  · rintro rfl
    exact s.high
  · unfold reads
    rw [row]
    exact ⟨by linarith only [d.1],d.2⟩

theorem cell_window (h : p.Paths W) (s : p.Origin w) (c : p.covers (p.label w) a) :
    Window p.t (p.reads a p.j) (p.B w.n) := by
  obtain ⟨lo,hi,fit⟩ := nearby h s c
  have row : a.row = w.row := c.1
  have d := abs_le.mp (h.last _ s.row _ _ s.time lo fit)
  have pass := s.passed p.j s.earlier.le le_rfl
  have bp := h.bpos w.n
  have ht : 2 ≤ p.t := h.rank p.j
  have wp := h.wpos w.n
  have strip := Check.strip s.prior s.score (gap ht bp) pass
  unfold Window reads
  rw [row]
  constructor
  · have low : 4*p.width w.n ≤ p.radius w.row (p.point a) p.j := by
      have stripLo : 8*p.width w.n ≤ p.radius w.row w.u p.j := strip.1
      linarith only [stripLo,d.1,hi,wp]
    have key := mul_le_mul_of_nonneg_left low
      (show 0 ≤ (2:ℝ)^113*(G p.t : ℝ)^2 by positivity)
    refine le_trans (le_of_eq ?_) key
    have id : cost p.t * p.width w.n = p.B w.n := mesh_id ht _
    unfold cost at id
    linarith only [id]
  · have raise := mul_le_mul_of_nonneg_left (s.score.trans (threshold_le bp _)) (h.dpos p.j)
    have cap := s.low p.j s.earlier le_rfl
    have bk := mul_le_mul_of_nonneg_right (bigK ht) bp.le
    have nn := mul_nonneg (h.dpos p.j) bp.le
    have step : 2*p.width w.n ≤ p.B w.n := twice_mesh ht bp
    change (4 * D (p.T p.j) + 1024) * p.B w.n ≤ K p.t * p.B w.n at bk
    linarith only [raise,strip.2,cap,bk,nn,step,hi,d.2,bp]


theorem correct_exponent (h : p.Paths W) (s : p.Origin w) (c : p.covers (p.label w) a) :
    p.exponent a = w.n := by
  have f : p.fits a w.n := ⟨cell_window h s c,c.2.2.2.symm⟩
  have ex : ∃ n, p.fits a n := ⟨_,f⟩
  have ok : p.fits a (p.exponent a) := by
    unfold exponent
    rw [dite_eq_left ex]
    exact ex.choose_spec
  exact slot_unique (h.rank p.j) h.base ok.1 f.1 (ok.2.trans f.2.symm)

theorem spacing (h : p.Paths W) (e f : Event H) (eq : e.n = f.n) :
    p.right e = p.right f ∨ p.right e + p.width e.n ≤ p.right f ∨
    p.right f + p.width e.n ≤ p.right e := by
  have pos := (h.wpos f.n).le
  unfold right
  rw [eq]
  rcases lt_trichotomy e.cell f.cell with lt | same | gt
  · have b : (e.cell : ℝ) + 1 ≤ f.cell := by exact_mod_cast lt
    right; left
    linarith only [mul_le_mul_of_nonneg_right b pos]
  · left; rw [same]
  · have b : (f.cell : ℝ) + 1 ≤ e.cell := by exact_mod_cast gt
    right; right
    linarith only [mul_le_mul_of_nonneg_right b pos]

theorem key (h : p.Paths W) (e f : Event H) (row : e.row = f.row)
    (b : p.B e.n = p.B f.n) (r : p.right e = p.right f) (early : e.early = f.early) :
    e = f := by
  have n := dy_inj h.base b
  unfold right at r
  rw [n] at r
  have cell : e.cell = f.cell := by
    exact_mod_cast add_right_cancel (mul_right_cancel₀ (h.wpos f.n).ne' r)
  cases e; cases f
  simp_all only

theorem input (h : p.Paths W) :
    Grid.Input p.ledger p.layout p.events p.atoms (p.g : ℝ) := by
  classical
  refine ⟨List.nodup_dedup _,fun a _ => h.bpos _,fun _ _ => h.upos.le,
    fun _ _ => rfl,h.dpos,fun i => bigK (h.rank i),?_,?_,?_,?_⟩
  · intro e he a _ nz
    obtain ⟨w,hw,rfl⟩ := (p.mem_events).mp he
    have s := h.source _ hw
    have c : p.covers (p.label w) a := by
      by_contra bad
      exact nz (show p.debit _ _ = 0 from ite_eq_right bad)
    have ne := correct_exponent h s c
    change p.debit (p.label w) a = p.unit ∧ (p.label w).row = a.row ∧
      p.B w.n = p.B (p.exponent a) ∧
      (p.right (p.label w) - p.width (p.exponent a) < p.point a ∧
       p.point a ≤ p.right (p.label w)) ∧
      Grid.Trace _ _ _ (p.B (p.exponent a)) w.early p.j
    rw [ne]
    exact ⟨by simp [debit,c],c.1.symm,rfl,p.interval c h.upos,trace h s c⟩
  · intro e _ f _ a _ _ be bf
    have ne : e.n = p.exponent a := dy_inj h.base be
    have nf : f.n = p.exponent a := dy_inj h.base bf
    have hs := spacing h e f (ne.trans nf.symm)
    rw [ne] at hs
    exact hs
  · intro e _ f _
    exact key h e f
  · intro e he
    obtain ⟨w,hw,rfl⟩ := (p.mem_events).mp he
    have s := h.source _ hw
    change cost p.t * tot p.atoms (p.debit (p.label w)) = p.B w.n
    rw [p.exact_payment _ s.row h.nd h.npos (fit_row h s)]
    exact mesh_id (h.rank p.j) (p.B w.n)

theorem volume (h : p.Paths W) :
    tot p.atoms p.ledger.budget ≤ 32*W*(128*(p.g : ℝ)) := by
  unfold atoms
  rw [total_flat]
  have sub : ∀ l ∈ p.rows, tot (p.rowAtoms l) p.ledger.budget ≤ (p.N : ℝ) * p.len l := by
    intro l hl
    rw [budget_eq, mul_comm _ (p.N : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (le_div_iff₀ h.upos).mp
    exact Nat.floor_le (div_nonneg (h.nonneg _ hl) h.upos.le)
  have m := Cross.mono p.rows sub
  rw [Cross.times] at m
  apply m.trans
  have hp := mul_le_mul_of_nonneg_left h.length (Nat.cast_nonneg (α := ℝ) p.N)
  rw [mul_comm _ (32 * W)] at hp
  simpa only [N, Nat.cast_mul, Nat.cast_ofNat] using hp

/-- Equation (alllabels) for the deduplicated provisional keys. -/
theorem allLabels (h : p.Paths W) :
    tot p.events (fun e => p.B e.n) ≤ 2^127*(p.g : ℝ)^3*W :=
  Cross.allLabels p.ledger p.events p.atoms p.g W
    (Grid.ledger _ _ (input h)) (Nat.cast_nonneg _) (volume h)

#print axioms gap
#print axioms cell_window
#print axioms exact_payment
#print axioms input
#print axioms volume
#print axioms allLabels

end Data


section Assembly
open Rounds

variable {I E A S C X M T J : Type}

/-- Reuse only the numerical entries of any book. The old labels, events
and atoms are discarded, even if their types are unrelated. -/
def install (b : Book I E A ℝ) (p : I → Data H) : Book I (Event H) (Atom H) ℝ where
  g := b.g
  invU := b.invU
  slots := b.slots
  marks := b.marks
  caught := b.caught
  Y := b.Y
  labels j := (p j).ledger
  events j := (p j).events
  atoms j := (p j).atoms

/-- Specialization of Rounds.core. No layout, ledger, cell count, slot
count, grid or volume certificates are needed as inputs. -/
theorem core (b : Book I E A ℝ) (L : List I) (W : ℝ)
    (a : I → Diagonal M T J X S C ℝ) (p : I → Data H)
    (d : I → I → Draw S ℝ) (pieces : I → I → S → Pieces C ℝ)
    (pw : 0 ≤ W) (pi : ∀ i ∈ L, 0 ≤ b.invU i)
    (later : ∀ i ∈ L, tot L (b.slots i) ≤ b.g i)
    (both : ∀ i ∈ L, DiagOK (a i) (b.invU i) W (b.g i))
    (mixed : ∀ i ∈ L, ∀ j ∈ L, OffOK b i j W (d i j) (pieces i j))
    (packed : ∀ j ∈ L, tot L (fun i => b.Y i j) ≤
      tot (p j).events (fun e => (p j).B e.n))
    (paths : ∀ j ∈ L, (p j).Paths W)
    (rank : ∀ j ∈ L, b.g j = ((p j).g : ℝ))
    (idx : I → ℕ)
    (order : L.Pairwise (fun i j => idx i < idx j))
    (geom : ∀ i ∈ L, b.g i = (nr (idx i):ℝ)+3)
    (size : ∀ i ∈ L, 2^(idx i)*b.invU i ≤ 3)
    (medium : I → ℝ) (hm : ∀ i ∈ L, medium i ≤ 2^126*W*scale b i) :
    tot L medium + tot L (fun i => (a i).heavy+(a i).light)
       + tot L (fun i => tot L (b.marks i)) ≤ 2^232*W := by
  have pg : ∀ i ∈ L, 1 ≤ b.g i := by
    intro i hi
    rw [rank i hi]
    exact_mod_cast (show 1 ≤ (p i).g from
      le_trans (by decide) (g3 ((paths i hi).rank (p i).j)))
  refine Rounds.core (install b p) L W a (fun j => (p j).layout) d pieces
    pw pg pi later both ?_ packed ?_ ?_ idx order geom size medium hm
  · intro i hi j hj
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := mixed i hi j hj
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  · intro j hj
    change Grid.Input (p j).ledger (p j).layout (p j).events (p j).atoms (b.g j)
    rw [rank j hj]
    exact Data.input (paths j hj)
  · intro j hj
    change tot (p j).atoms (p j).ledger.budget ≤ 32*W*(128*b.g j)
    rw [rank j hj]
    exact Data.volume (paths j hj)

#print axioms core
end Assembly


/-! From finite tables to the common adjusted coordinate. This part is
independent of how the individual round length equations were solved. -/
namespace Linear
open Finset
variable {n : ℕ} (L : Fin n → ℝ) (R : Fin (n+1) → ℝ)

/-- The coordinate at a full time. Zero length steps are allowed. -/
def atTime (m : Fin (n+1)) := ∑ i : Fin n, if i.val < m.val then L i else 0

theorem first : atTime L 0 = 0 := by simp [atTime]
theorem final : atTime L (Fin.last n) = ∑ i, L i := by
  simp [atTime]

theorem next (i : Fin n) : atTime L i.succ = atTime L i.castSucc + L i := by
  have eq : ∀ k : Fin n,
      (if k.val < i.succ.val then L k else 0) =
      (if k.val < i.castSucc.val then L k else 0) + (if k = i then L i else 0) := by
    intro k
    by_cases same : k = i
    · simp [same]
    · rw [ite_eq_right same,add_zero]
      simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
  unfold atTime
  simp_rw [eq]
  simp [sum_add_distrib]

theorem mono (nn : ∀ i, 0 ≤ L i) : Monotone (atTime L) := by
  intro x y h
  unfold atTime
  apply sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | exact nn i | omega

theorem tel (f : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  linarith only [h]

def used (x : ℝ) (i : Fin n) :=
  min x (atTime L i.succ) - min x (atTime L i.castSucc)

def slope (i : Fin n) := (R i.succ - R i.castSucc) / L i

/-- Linear on each step, constant on the whole tail. -/
def read (x : ℝ) := R 0 + ∑ i, slope L R i * used L x i

theorem used_mono (nn : ∀ i, 0 ≤ L i) {x y : ℝ} (xy : x ≤ y) (i : Fin n) :
    used L x i ≤ used L y i := by
  have := nn i
  unfold used
  rw [next]
  simp only [min_def]
  split_ifs <;> linarith

theorem total_used {x : ℝ} (hx : 0 ≤ x) :
    ∑ i, used L x i = min x (atTime L (Fin.last n)) := by
  have h := tel (fun i => min x (atTime L i))
  rw [first,min_eq_right hx,sub_zero] at h
  exact h

theorem variation {C x y : ℝ} (nn : ∀ i, 0 ≤ L i) (hc : 0 ≤ C)
    (delta : ∀ i : Fin n, |R i.succ - R i.castSucc| ≤ C * L i)
    (hx : 0 ≤ x) (xy : x ≤ y) : |read L R y - read L R x| ≤ C * (y-x) := by
  have sl : ∀ i, |slope L R i| ≤ C := by
    intro i
    unfold slope
    rcases (nn i).eq_or_lt with z|pos
    · simpa [← z] using hc
    · rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
      exact delta i
  unfold read
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, C * (used L y i - used L x i) := by
      apply sum_le_sum
      intro i _
      have hi := sub_nonneg.mpr (used_mono L nn xy i)
      rw [← mul_sub,abs_mul,abs_of_nonneg hi]
      exact mul_le_mul_of_nonneg_right (sl i) hi
    _ ≤ _ := by
      rw [← mul_sum,sum_sub_distrib,total_used L hx,total_used L (hx.trans xy)]
      apply mul_le_mul_of_nonneg_left _ hc
      simp only [min_def]
      split_ifs <;> linarith

theorem at_full {C : ℝ} (nn : ∀ i, 0 ≤ L i)
    (delta : ∀ i : Fin n, |R i.succ - R i.castSucc| ≤ C * L i)
    (m : Fin (n+1)) : read L R (atTime L m) = R m := by
  let f := fun i : Fin (n+1) => R (min m i)
  have eq : ∀ i, slope L R i * used L (atTime L m) i =
      f i.succ - f i.castSucc := by
    intro i
    unfold used f
    by_cases h : i.val < m.val
    · have s : i.succ ≤ m := h
      have z : i.castSucc ≤ m := Nat.le_of_lt h
      rw [min_eq_right s, min_eq_right z,min_eq_right (mono L nn s),
        min_eq_right (mono L nn z),next,add_sub_cancel_left]
      unfold slope
      by_cases zero : L i = 0
      · have eq := delta i
        rw [zero, mul_zero,abs_nonpos_iff] at eq
        simp [eq]
      · exact div_mul_cancel₀ _ zero
    · have s : m ≤ i.succ := by change m.val ≤ i.val + 1; omega
      have z : m ≤ i.castSucc := Nat.le_of_not_lt h
      rw [min_eq_left s,min_eq_left z,min_eq_left (mono L nn s),min_eq_left (mono L nn z)]
      simp
  unfold read
  simp_rw [eq]
  rw [tel]
  unfold f
  rw [min_eq_left (Fin.le_last m),min_eq_right (Fin.zero_le m)]
  ring

theorem tail {x : ℝ} (nn : ∀ i, 0 ≤ L i) (hx : atTime L (Fin.last n) ≤ x) :
    read L R x = read L R (atTime L (Fin.last n)) := by
  have h : ∀ i, atTime L i ≤ atTime L (Fin.last n) := fun i => mono L nn (Fin.le_last i)
  have eq : ∀ i, used L x i = used L (atTime L (Fin.last n)) i := by
    intro i
    unfold used
    rw [min_eq_right ((h _).trans hx), min_eq_right ((h _).trans hx),
      min_eq_right (h _), min_eq_right (h _)]
  simp only [read, eq]

#print axioms variation
#print axioms at_full
end Linear


/-! Concrete bridge to RadiusGeom. Number tests 0,...,j (the old
radius of test 0 is R⁰). The data beyond j have no role. -/
structure Visit (n : ℕ) (H : Type) where
  birth : Fin (n+1)
  time : Fin (n+1)
  y : H
  row : H
  early : ℕ
  exponent : ℕ

structure Table (n : ℕ) (H : Type) where
  test : ℕ → RadiusGeom.Test n H
  late : ℕ
  d : RadiusGeom.Distance n H
  motion : Fin n → H → ℝ
  base : ℝ
  top : ℝ
  visits : List (Visit n H)

namespace Table
open Finset RadiusGeom
variable {n : ℕ} [Fintype H] (p : Table n H)

def T (k : ℕ) := (p.test (min k p.late)).T
def W := budget p.top p.motion

def oldLength : ℕ → Fin n → H → ℝ
  | 0 => fun s l => 3*p.motion s l
  | k+1 => (p.test k).X

def accrued : ℕ → Fin n → H → ℝ
  | 0 => 0
  | k+1 => accrue (accrued k) (D (p.T k)) (p.test k).R

def gridLength := adjusted (p.test p.late).X (p.accrued (p.late+1)) (p.test p.late).R
def L (l : H) (s : Fin n) := p.gridLength s l
def R (l : H) (k : ℕ) (t : Fin (n+1)) := (p.test k).R t l
def rowLength (l : H) := Linear.atTime (p.L l) (Fin.last n) + 3*p.top
def B (w : Visit n H) := dy p.base w.exponent
def cut (w : Visit n H) := Data.threshold (p.T p.late / 2) (p.B w)
def tests := (List.range (p.late+1)).map p.test

def witness (w : Visit n H) : Witness H where
  row := w.row
  n := w.exponent
  early := w.early
  u := Linear.atTime (p.L w.row) w.time
  old k := (p.test k).R w.birth w.y
  dist := p.d w.birth w.time w.y w.row
  delay k := RadiusGeom.span (p.test k).X w.birth w.time w.row
  score := p.cut w

def data : Data H where
  rows := (univ : Finset H).toList
  len := p.rowLength
  radius h x k := Linear.read (p.L h) (p.R h k) x
  T := p.T
  j := p.late
  base := p.base
  source := p.visits.map p.witness

/-- Birth and full-time hypotheses only. The score is the actual maximum
over the whole history. No interpolated estimate appears in this input. -/
structure Chosen (w : Visit n H) : Prop where
  bound : p.B w ≤ p.top
  earlier : w.early < p.late
  high : K (p.T w.early) * p.B w < (p.test w.early).R w.birth w.y
  low : ∀ k, w.early < k → k ≤ p.late → (p.test k).R w.birth w.y ≤ 193*p.B w
  prior : Data.threshold (p.T p.late) (p.B w) ≤ (p.test p.late).R w.birth w.y
  future : w.birth ≤ w.time
  score : RadiusGeom.score p.d w.birth w.time w.y w.row p.tests ≤ p.cut w

/-- A finite execution of the length equations, in chronological order. -/
structure History : Prop where
  base : 0 < p.base
  top : 0 ≤ p.top
  motion : ∀ t i, 0 ≤ p.motion t i
  rank : ∀ k ≤ p.late, 2 ≤ (p.test k).T
  start : p.T 0 = Fintype.card H + 1
  half : ∀ k < p.late, p.T (k+1) = p.T k / 2
  step : ∀ k ≤ p.late, Round (p.T k) (D (p.T k)) (K (p.T k)) p.top
    (diagonal p.d) (p.test k).R (p.oldLength k) (p.test k).X
  chosen : ∀ w ∈ p.visits, p.Chosen w

variable {p}

theorem History.rank_all (h : p.History) (k : ℕ) : 2 ≤ p.T k :=
  h.rank _ (min_le_right _ _)

theorem History.control (h : p.History) (k : ℕ) (hk : k ≤ p.late) :
    Control (p.T k) p.top p.motion (p.oldLength k) (p.accrued k) := by
  induction k with
  | zero =>
    rw [h.start]
    exact initialControl h.top h.motion
  | succ k ih =>
    rw [h.half k hk]
    exact (ih (Nat.le_of_succ_le hk)).next (h.rank_all k) (h.step k (Nat.le_of_succ_le hk))

theorem History.bound (h : p.History) :
    withTails p.top p.gridLength ≤ 32*p.W :=
  (h.control p.late le_rfl).grid (h.rank_all _) (h.step p.late le_rfl)

theorem History.xpos (h : p.History) (s : Fin n) (l : H) : 0 ≤ (p.test p.late).X s l :=
  ((h.control p.late le_rfl).next (h.rank_all _) (h.step _ le_rfl)).nonneg s l

theorem History.apos (h : p.History) (s : Fin n) (l : H) :
    0 ≤ p.accrued (p.late+1) s l :=
  ((h.control p.late le_rfl).next (h.rank_all _) (h.step _ le_rfl)).accrued s l

theorem History.delta_last (h : p.History) (l : H) (s : Fin n) :
    |p.R l p.late s.succ - p.R l p.late s.castSucc| ≤ 1 * p.L l s := by
  unfold R L gridLength adjusted change
  linarith only [h.xpos s l,h.apos s l]

theorem History.nonneg (h : p.History) (l : H) (s : Fin n) : 0 ≤ p.L l s := by
  have h0 := (abs_nonneg _).trans (h.delta_last l s)
  rwa [one_mul] at h0

theorem History.dpos (h : p.History) (k : ℕ) : 0 < D (p.T k) :=
  (paperParams (h.rank_all k)).posD

theorem History.delta (h : p.History) (l : H) (k : ℕ) (hk : k ≤ p.late) (s : Fin n) :
    |p.R l k s.succ - p.R l k s.castSucc| ≤ D (p.T k) * p.L l s := by
  have acc : ∀ i, k ≤ i → i ≤ p.late →
      1 / D (p.T k) * |change (p.test k).R s l| ≤ p.accrued (i+1) s l := by
    intro i ki ij
    induction ki with
    | refl =>
      rw [accrued,accrue]
      exact le_add_of_nonneg_left ((h.control _ hk).accrued s l)
    | @step i ki ih =>
      rw [accrued,accrue]
      exact (ih (Nat.le_of_succ_le ij)).trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg zero_le_one (h.dpos _).le) (abs_nonneg _)))
  have u := (acc p.late hk le_rfl).trans
    (le_add_of_nonneg_left (add_nonneg (h.xpos s l) (abs_nonneg (change (p.test p.late).R s l))))
  rw [one_div, inv_mul_le_iff₀ (h.dpos _)] at u
  exact u

theorem History.full (h : p.History) (l : H) (k : ℕ) (hk : k ≤ p.late) (u : Fin (n+1)) :
    p.data.radius l (Linear.atTime (p.L l) u) k = (p.test k).R u l :=
  Linear.at_full _ _ (h.nonneg l) (h.delta l k hk) u

theorem sum_rows (f : H → ℝ) : tot (univ : Finset H).toList f = ∑ i, f i := by
  classical
  have eq : ∀ xs : List H, tot xs f = (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [Cross.cons,List.map_cons,List.sum_cons,ih]
  rw [eq,← List.sum_toFinset f (nodup_toList _)]
  simp

theorem total_length (p : Table n H) :
    tot p.data.rows p.data.len = withTails p.top p.gridLength := by
  change tot (univ : Finset H).toList p.rowLength = _
  rw [sum_rows]
  simp only [rowLength,Linear.final,L,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_comm]
  unfold withTails total
  ring


theorem History.params (h : p.History) :
    ∀ k ∈ p.tests, Params k.T k.den k.capK := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  exact paperParams (h.rank i (Nat.le_of_lt_succ (List.mem_range.mp hi)))

theorem History.origin (h : p.History) (w : Visit n H) (s : p.Chosen w) :
    p.data.Origin (p.witness w) := by
  have mono := Linear.mono _ (h.nonneg w.row)
  have hb : 0 < p.B w := dy_pos h.base _
  refine ⟨by simp [data],?_,?_,s.earlier,s.high,s.low,s.prior,le_rfl,?_⟩
  · have z := mono (Fin.zero_le w.time)
    rw [Linear.first] at z
    exact z
  · have room := (twice_mesh (h.rank_all p.late) hb).trans s.bound
    change Linear.atTime (p.L w.row) w.time + 2*mesh (p.T p.late) (p.B w) ≤
      Linear.atTime (p.L w.row) (Fin.last n) + 3*p.top
    exact add_le_add (mono (Fin.le_last w.time)) (room.trans (by linarith only [h.top]))
  · intro k _ kj
    have kj' : k ≤ p.late := kj
    have pass := ((score_iff h.params _ _ _ _ _).mp s.score).2.2 (p.test k)
      (List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le kj'),rfl⟩)
    change Check.Pass (D (p.T k)) (K (p.T k)) ((p.test k).R w.birth w.y)
      (p.data.radius w.row (Linear.atTime (p.L w.row) w.time) k) _ _ _
    rw [h.full w.row k kj' w.time,show p.T k = (p.test k).T by
      unfold T; rw [min_eq_left kj']]
    exact pass

theorem History.paths (h : p.History) : p.data.Paths p.W := by
  refine ⟨h.base,h.rank_all,nodup_toList _,?_,(total_length p).trans_le h.bound,?_,?_,?_⟩
  · intro l _
    change 0 ≤ p.rowLength l
    rw [rowLength, Linear.final]
    exact add_nonneg (sum_nonneg fun s _ => h.nonneg l s)
      (mul_nonneg (by norm_num) h.top)
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact h.origin v (h.chosen v hv)
  · intro l _ u v hu huv _ k hk
    exact Linear.variation _ _ (h.nonneg l) (h.dpos k).le (h.delta l k hk) hu huv
  · intro l _ u v hu huv _
    have dv := Linear.variation _ _ (h.nonneg l) zero_le_one (h.delta_last l) hu huv
    rw [one_mul] at dv
    exact dv

theorem History.grid (h : p.History) :
    Grid.Input p.data.ledger p.data.layout p.data.events p.data.atoms (p.data.g : ℝ) :=
  Data.input h.paths

theorem History.volume (h : p.History) :
    tot p.data.atoms p.data.ledger.budget ≤ 32*p.W*(128*(p.data.g : ℝ)) :=
  Data.volume h.paths

theorem History.allLabels (h : p.History) :
    tot p.data.events (fun e => dy p.base e.n) ≤
      2^127 * (G (p.T p.late) : ℝ)^3 * budget p.top p.motion :=
  Data.allLabels h.paths

#print axioms History.control
#print axioms History.full
#print axioms History.paths
#print axioms History.grid
#print axioms History.volume
#print axioms History.allLabels


/-- The test list in Run is stored newest first. -/
def chain (p : Table n H) (q : ℕ) := ((List.range q).map p.test).reverse

omit [Fintype H] in
theorem chain_succ (p : Table n H) (q : ℕ) :
    p.chain (q+1) = p.test q :: p.chain q := by
  simp [chain,List.range_succ]

def Ran (p : Table n H) (q : ℕ) : Prop :=
  ∃ u S X, Run p.top p.motion p.d u S X (p.chain q)

/-- The only non-mark geometric inputs are Motion and the defining Run. -/
structure Executed (p : Table n H) : Prop where
  base : 0 < p.base
  motion : Motion p.top p.motion p.d
  run : p.Ran (p.late+1)

def nextRank (p : Table n H) : ℕ → ℕ
  | 0 => Fintype.card H + 1
  | i+1 => (p.test i).T / 2

theorem output (m : Motion p.top p.motion p.d) {q u : ℕ} {S X}
    (run : Run p.top p.motion p.d u S X (p.chain q)) :
    u = p.nextRank q ∧ X = p.oldLength q := by
  cases q with
  | zero =>
    rw [show p.chain 0 = [] by simp [chain]] at run
    cases run
    exact ⟨rfl,rfl⟩
  | succ k =>
    rw [chain_succ] at run
    obtain ⟨a,b,_⟩ := run.peel m
    exact ⟨a,b⟩

theorem prefix_run (m : Motion p.top p.motion p.d) {q : ℕ} (run : p.Ran q) :
    ∀ i ≤ q, p.Ran i := by
  induction q with
  | zero =>
    intro i hi
    rwa [Nat.eq_zero_of_le_zero hi]
  | succ q ih =>
    intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · exact run
    · obtain ⟨u,S,X,r⟩ := run
      rw [chain_succ] at r
      obtain ⟨_,_,_,_,⟨L,prev,_⟩,_⟩ := r.peel m
      exact ih ⟨_,_,L,prev⟩ _ (Nat.le_of_lt_succ lt)

theorem Executed.round (h : p.Executed) (k : ℕ) (hk : k ≤ p.late) :
    2 ≤ (p.test k).T ∧ (p.test k).T = p.nextRank k ∧
    Round (p.test k).T (p.test k).den (p.test k).capK p.top (diagonal p.d)
      (p.test k).R (p.oldLength k) (p.test k).X := by
  obtain ⟨u,S,X,r⟩ := prefix_run h.motion h.run (k+1) (Nat.succ_le_succ hk)
  rw [chain_succ] at r
  obtain ⟨_,_,ht,_,⟨L,prev,out⟩,_⟩ := r.peel h.motion
  obtain ⟨a,b⟩ := output h.motion prev
  exact ⟨ht,a,b ▸ out⟩

theorem Executed.history (h : p.Executed) (chosen : ∀ w ∈ p.visits, p.Chosen w) :
    p.History := by
  refine ⟨h.base,h.motion.base,h.motion.nonneg,fun k hk => (h.round k hk).1,
    ?_,?_,?_,chosen⟩
  · simpa [T,nextRank] using (h.round 0 (Nat.zero_le _)).2.1
  · intro k hk
    rw [T,T,min_eq_left (Nat.succ_le_of_lt hk),min_eq_left hk.le]
    exact (h.round _ hk).2.1
  · intro k hk
    rw [T,min_eq_left hk]
    exact (h.round k hk).2.2

theorem Executed.allLabels (h : p.Executed) (chosen : ∀ w ∈ p.visits, p.Chosen w) :
    tot p.data.events (fun e => dy p.base e.n) ≤
      2^127 * (G (p.T p.late) : ℝ)^3 * budget p.top p.motion :=
  (h.history chosen).allLabels

#print axioms Executed.allLabels


theorem Executed.prior_run (h : p.Executed) (k : ℕ) (hk : k ≤ p.late) :
    ∃ L, Run p.top p.motion p.d (p.test k).T (p.test k).R L (p.chain k) := by
  obtain ⟨u,S,X,r⟩ := prefix_run h.motion h.run (k+1) (Nat.succ_le_succ hk)
  rw [chain_succ] at r
  obtain ⟨_,_,_,_,⟨L,prev,_⟩,_⟩ := r.peel h.motion
  exact ⟨L,prev⟩

theorem Executed.horizontal (h : p.Executed) (k : ℕ) (hk : k ≤ p.late) (t i j) :
    (p.test k).R t i - (p.test k).R t j ≤ p.d t t i j := by
  obtain ⟨_,r⟩ := h.prior_run k hk
  exact (r.state h.motion).inv.horizontal t i j

theorem Executed.nested (h : p.Executed) (t l) {a b : ℕ}
    (ab : a ≤ b) (bj : b ≤ p.late) :
    (p.test b).R t l ≤ (p.test a).R t l := by
  induction ab with
  | refl => exact le_rfl
  | @step b ab ih =>
    obtain ⟨_,r⟩ := h.prior_run (b+1) bj
    rw [chain_succ] at r
    exact ((r.peel h.motion).2.2.2.1.nested t l).trans (ih (Nat.le_of_succ_le bj))

structure Mark (n : ℕ) (H : Type) where
  birth : Fin (n+1)
  x : H
  y : H
  early : ℕ
  exponent : ℕ

def Mark.visit (m : Mark n H) (l : H) (u : Fin (n+1)) : Visit n H :=
  ⟨m.birth,u,m.y,l,m.early,m.exponent⟩

def weight (p : Table n H) (m : Mark n H) := dy p.base m.exponent
def U (p : Table n H) := p.T p.late / 2

/-- Local hypotheses at the marked endpoints before selecting witnesses.
The early and late indices here are zero-based. -/
structure Crossing (p : Table n H) (S : Fin (n+1) → H → ℝ) (m : Mark n H) : Prop where
  bound : p.weight m ≤ p.top
  earlier : m.early < p.late
  nearby : p.d m.birth m.birth m.x m.y ≤ 192*p.weight m
  large : (K (p.T m.early)+192) * p.weight m < (p.test m.early).R m.birth m.x
  x_after : (p.test (m.early+1)).R m.birth m.x <
    Data.threshold (p.T m.early/2) (p.weight m)
  y_before : Data.threshold (p.T p.late) (p.weight m) ≤ (p.test p.late).R m.birth m.y
  y_after : S m.birth m.y < Data.threshold p.U (p.weight m)

/-- Each original crossing produces a full set of witnesses on distinct
physical rows, with a score satisfying every test in the common history. -/
theorem Executed.select (h : p.Executed) {S : Fin (n+1) → H → ℝ} {X u}
    (run : Run p.top p.motion p.d u S X (p.chain (p.late+1)))
    (m : Mark n H) (c : p.Crossing S m) :
    ∃ f : Fin p.U → H, Function.Injective f ∧
      ∀ i, ∃ v, p.Chosen (m.visit (f i) v) := by
  have bp : 0 < p.weight m := dy_pos h.base _
  have ht : 2 ≤ p.T p.late := by
    simpa only [T,min_self] using (h.round p.late le_rfl).1
  have high : K (p.T m.early) * p.weight m < (p.test m.early).R m.birth m.y := by
    have near := h.horizontal _ c.earlier.le m.birth m.x m.y
    linarith only [near,c.nearby,c.large]
  have low : ∀ k, m.early < k → k ≤ p.late → (p.test k).R m.birth m.y ≤ 193*p.weight m := by
    intro k ik kj
    have near := h.horizontal (m.early+1) c.earlier m.birth m.y m.x
    rw [h.motion.symm m.birth m.y m.x] at near
    apply (h.nested m.birth m.y (Nat.succ_le_of_lt ik) kj).trans
    linarith only [near,c.nearby,c.x_after,Data.threshold_le bp (p.T m.early/2)]
  have gap := Data.gap ht bp
  have lt : Data.threshold p.U (p.weight m) < (p.test p.late).R m.birth m.y := by
    unfold U
    linarith only [gap,mesh_pos ht bp,c.y_before]
  have cap : Data.threshold p.U (p.weight m) < 4*p.top := by
    linarith only [Data.threshold_le bp p.U, c.bound,bp]
  have uid : u = p.U := by
    rw [(output h.motion run).1]
    simp [nextRank,U,T]
  rw [chain_succ,uid] at run
  have cut := (run.peel h.motion).2.2.2.1
  have enough := Check.rawWitnesses lt cap ((cut m.birth m.y _).mp c.y_after.le)
  obtain ⟨f,inj,all⟩ := enough
  refine ⟨f,fun {_ _} e => inj _ _ e,?_⟩
  intro i
  obtain ⟨v,future,z,d,pass⟩ := all i
  refine ⟨v,c.bound,c.earlier,high,low,c.y_before,future,?_⟩
  have pars : ∀ t ∈ p.tests, Params t.T t.den t.capK := by
    intro t mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    exact paperParams (h.round k (Nat.le_of_lt_succ (List.mem_range.mp hk))).1
  apply (score_iff pars _ _ _ _ _).mpr
  refine ⟨z,d,?_⟩
  intro test mem
  apply pass
  rw [← chain_succ]
  exact List.mem_reverse.mpr mem

#print axioms Executed.select


/-- A finite list, including repeated occurrences of a mark, is allowed.
The list of provisional keys is deduplicated only after choosing rows. -/
theorem Executed.gather (h : p.Executed) {S : Fin (n+1) → H → ℝ} {X u}
    (run : Run p.top p.motion p.d u S X (p.chain (p.late+1)))
    (ms : List (Mark n H)) (c : ∀ m ∈ ms, p.Crossing S m) :
    ∃ vs : List (Visit n H), (∀ v ∈ vs, p.Chosen v) ∧
      ∀ m ∈ ms, ∃ f : Fin p.U → H, Function.Injective f ∧
        ∀ i, ∃ t, m.visit (f i) t ∈ vs := by
  induction ms with
  | nil => exact ⟨[],by simp⟩
  | cons m ms ih =>
    obtain ⟨vs,good,covers⟩ := ih (fun m hm => c m (List.mem_cons_of_mem _ hm))
    obtain ⟨f,inj,all⟩ := h.select run m (c m (by simp))
    obtain ⟨t,ok⟩ := Classical.axiomOfChoice all
    let take := fun i => m.visit (f i) (t i)
    refine ⟨List.ofFn take ++ vs,?_,?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
        exact ok i
      · exact good _ hv
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨f,inj,fun i => ⟨t i,List.mem_append.mpr
          (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩⟩
      · obtain ⟨g,ig,ts⟩ := covers a ha
        refine ⟨g,ig,?_⟩
        intro i
        obtain ⟨u,hu⟩ := ts i
        exact ⟨u,List.mem_append.mpr (Or.inr hu)⟩

/-- The pre-merge event contains the exact grid location computed from
the original full-time witness. -/
def keyOf (p : Table n H) (v : Visit n H) := p.data.label (p.witness v)

def represented (p : Table n H) (m : Mark n H) : Prop :=
  ∃ f : Fin p.U → H, Function.Injective f ∧ ∀ i, ∃ t,
    let v := m.visit (f i) t
    v ∈ p.visits ∧ p.Chosen v ∧ p.keyOf v ∈ p.data.events ∧
    (p.keyOf v).row = f i ∧ (p.keyOf v).early = m.early ∧
    p.data.ledger.b (p.keyOf v) = p.weight m

/-- Construction directly from the endpoint inequalities and a Run.
The visits field of the template p is overwritten. The output is usable
in GridGeom.core via History.paths, or on its own in the second grid. -/
theorem provision (p : Table n H) (base : 0 < p.base)
    (motion : Motion p.top p.motion p.d) {S : Fin (n+1) → H → ℝ} {X u}
    (run : Run p.top p.motion p.d u S X (p.chain (p.late+1)))
    (ms : List (Mark n H)) (c : ∀ m ∈ ms, p.Crossing S m) :
    ∃ vs : List (Visit n H), let q := {p with visits := vs}
      q.History ∧ (∀ m ∈ ms, q.represented m) ∧
      Grid.Input q.data.ledger q.data.layout q.data.events q.data.atoms (q.data.g : ℝ) ∧
      tot q.data.atoms q.data.ledger.budget ≤ 32*p.W*(128*(q.data.g : ℝ)) ∧
      tot q.data.events q.data.ledger.b ≤ 2^127 * (q.data.g : ℝ)^3 * p.W := by
  have h : p.Executed := ⟨base,motion,u,S,X,run⟩
  obtain ⟨vs,good,covers⟩ := h.gather run ms c
  let q := {p with visits := vs}
  have hq : q.Executed := ⟨base,motion,u,S,X,run⟩
  have goodQ : ∀ v ∈ vs, q.Chosen v := by
    intro v hv
    obtain ⟨a,b,c,d,e,f,g⟩ := good v hv
    exact ⟨a,b,c,d,e,f,g⟩
  have hh : q.History := hq.history goodQ
  refine ⟨vs,hh,?_,hh.grid,hh.volume,hh.allLabels⟩
  intro m hm
  obtain ⟨f,inj,ts⟩ := covers m hm
  refine ⟨f,inj,?_⟩
  intro i
  obtain ⟨t,ht⟩ := ts i
  refine ⟨t,ht,goodQ _ ht,?_,rfl,rfl,rfl⟩
  exact q.data.mem_events.mpr ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,rfl⟩

#print axioms provision


/-- The exact bin read by Rounds.finite564. -/
def bin (p : Table n H) := (Nat.clog 2 (p.T p.late)).pred

theorem bin_eq (h : p.History) :
    (p.data.g : ℝ) = (Rounds.nr p.bin : ℝ) + 3 := by
  have nr_eq : ∀ t, (Rounds.nr t : ℝ) = (t : ℝ) := by
    intro t
    induction t with
    | zero => simp [Rounds.nr]
    | succ t ih => rw [Rounds.nr,ih,Nat.cast_succ]
  rw [nr_eq]
  change (G (p.T p.late) : ℝ) = _
  have ht := Nat.clog_pos (b := 2) (by decide) (h.rank_all p.late)
  exact_mod_cast (show G (p.T p.late) = p.bin + 3 by unfold G bin; rw [Nat.pred_eq_sub_one]; omega)

theorem bin_cost (h : p.History) :
    (2:ℝ)^p.bin * (1 / (p.U : ℝ)) ≤ 3 := by
  have ht := h.rank_all p.late
  have pow : 2^p.bin < p.T p.late :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) ht
  have pos : (0:ℝ) < p.U := by exact_mod_cast (show 0 < p.U by unfold U; omega)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ pos]
  exact_mod_cast (show 2^p.bin ≤ 3*p.U by unfold U; omega)

open Rounds in
/-- Drop-in version for the finite histories returned by provision. The
caller retains its own non-geometric book and second-grid packing data. -/
theorem core {I E A S C X M F J : Type} (b : Book I E A ℝ) (L : List I) (W : ℝ)
    (a : I → Diagonal M F J X S C ℝ) (tables : I → Table n H)
    (d : I → I → Draw S ℝ) (pieces : I → I → S → Pieces C ℝ)
    (pw : 0 ≤ W)
    (later : ∀ i ∈ L, tot L (b.slots i) ≤ b.g i)
    (both : ∀ i ∈ L, DiagOK (a i) (b.invU i) W (b.g i))
    (mixed : ∀ i ∈ L, ∀ j ∈ L, OffOK b i j W (d i j) (pieces i j))
    (packed : ∀ j ∈ L, tot L (fun i => b.Y i j) ≤
      tot (tables j).data.events (fun e => dy (tables j).base e.n))
    (history : ∀ j ∈ L, (tables j).History)
    (weight : ∀ j ∈ L, (tables j).W = W)
    (rank : ∀ j ∈ L, b.g j = ((tables j).data.g : ℝ))
    (inverse : ∀ j ∈ L, b.invU j = 1 / ((tables j).U : ℝ))
    (order : L.Pairwise (fun i j => (tables i).bin < (tables j).bin))
    (medium : I → ℝ) (hm : ∀ i ∈ L, medium i ≤ 2^126*W*scale b i) :
    tot L medium + tot L (fun i => (a i).heavy+(a i).light)
       + tot L (fun i => tot L (b.marks i)) ≤ 2^232*W := by
  refine GridGeom.core b L W a (fun j => (tables j).data) d pieces pw ?_
    later both mixed packed ?_ rank (fun i => (tables i).bin) order ?_ ?_ medium hm
  · intro i hi
    rw [inverse i hi]
    positivity
  · intro j hj
    rw [← weight j hj]
    exact (history j hj).paths
  · intro i hi
    exact (rank i hi).trans (bin_eq (history i hi))
  · intro i hi
    rw [inverse i hi]
    exact bin_cost (history i hi)

#print axioms core
end Table
end GridGeom
end

