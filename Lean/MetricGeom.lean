import Spec
import Double
import Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Signed prices, proof.tex 399–415. All sums are over finite coordinate
types. Projection is pushforward along a map of coordinates. For the
binary tree the map is restriction of a Boolean history to its prefix. -/

noncomputable section
namespace MetricGeom

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def mass (x : I → ℝ) : ℝ := ∑ i, |x i|
def gap (x y : I → ℝ) : ℝ := mass (x - y)
def wedge (x y : I → ℝ) (i j : I) : ℝ := x i * y j - y i * x j
def area (x y : I → ℝ) : ℝ := ∑ i, ∑ j, |wedge x y i j|
def B (L : ℝ) (x y : I → ℝ) : ℝ := gap x y + area x y / L
def f (L s : ℝ) : ℝ := L * s / (L + s)
def rho (L : ℝ) (x y : I → ℝ) : ℝ := f L (B L x y)

variable (x y z : I → ℝ)

theorem mass_nonneg : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem gap_nonneg : 0 ≤ gap x y := mass_nonneg _
theorem gap_self : gap x x = 0 := by simp [gap, mass]
theorem gap_symm : gap x y = gap y x := by
  simp only [gap, mass, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem gap_eq_zero : gap x y = 0 ↔ x = y := by
  constructor
  · intro h
    have e := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => |(x-y) i|) (fun _ _ => abs_nonneg _)).mp h
    exact funext fun i => sub_eq_zero.mp (abs_eq_zero.mp (e i (Finset.mem_univ i)))
  · rintro rfl
    exact gap_self x

theorem gap_tri : gap x z ≤ gap x y + gap y z := by
  simp only [gap, mass, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (x i) (y i) (z i)

theorem gap_le : gap x y ≤ mass x + mass y := by
  simp only [gap, mass, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub (x i) (y i)

theorem area_nonneg : 0 ≤ area x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem area_self : area x x = 0 := by simp [area, wedge]

theorem area_symm : area x y = area y x := by
  unfold area wedge
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem area_le : area x y ≤ 2 * mass x * mass y := by
  calc
    _ ≤ ∑ i, ∑ j, (|x i| * |y j| + |y i| * |x j|) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [← abs_mul, ← abs_mul]
      exact abs_sub _ _
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mass]
      ring

theorem area_le_gap : area x y ≤ 2 * gap x y * mass y := by
  have e : wedge x y = wedge (x-y) y := by
    funext i j
    simp only [wedge, Pi.sub_apply]
    ring
  unfold area
  rw [e]
  exact area_le (x-y) y

omit [Fintype I] in
theorem wedge_identity (i j : I) :
    wedge x z i j = wedge x y i j + wedge y z i j + wedge (x-y) (z-y) i j := by
  simp only [wedge, Pi.sub_apply]
  ring

theorem area_tri : area x z ≤ area x y + area y z + 2 * gap x y * gap y z := by
  calc
    _ ≤ area x y + area y z + area (x-y) (z-y) := by
      simp only [area, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [wedge_identity x y z i j]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [gap_symm y z]
      exact add_le_add le_rfl (area_le (x-y) (z-y))

section Projection
variable [DecidableEq J] [DecidableEq K] (p : I → J) (q : J → K)

/-- Sum the actual signed coordinates in each fibre, including empty fibres. -/
def push (p : I → J) (x : I → ℝ) (j : J) : ℝ :=
  ∑ i with p i = j, x i

omit [Fintype J] in
theorem push_sub : push p (x - y) = push p x - push p y := by
  funext j
  simp only [push, Pi.sub_apply, Finset.sum_sub_distrib]

theorem push_weight (g : J → ℝ) :
    ∑ j, push p x j * g j = ∑ i, x i * g (p i) := by
  rw [← Finset.sum_fiberwise Finset.univ p (fun i => x i * g (p i))]
  apply Finset.sum_congr rfl
  intro j _
  rw [push, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

omit [Fintype K] in
theorem push_comp : push q (push p x) = push (q ∘ p) x := by
  funext k
  simpa [push, Function.comp_def, Finset.sum_filter] using
    push_weight x p (fun j => if q j = k then 1 else 0)

theorem mass_push : mass (push p x) ≤ mass x := by
  unfold mass push
  rw [← Finset.sum_fiberwise Finset.univ p (fun i => |x i|)]
  exact Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs x _

theorem gap_push : gap (push p x) (push p y) ≤ gap x y := by
  rw [gap, ← push_sub]
  exact mass_push (x-y) p

/-- Projecting only the second tensor factor. The remaining difference
to the fully projected area is the term used in the gain lemma. -/
def mixed (p : I → J) (x y : I → ℝ) : ℝ :=
  ∑ i, ∑ k, |x i * push p y k - y i * push p x k|

theorem mixed_le : mixed p x y ≤ area x y := by
  apply Finset.sum_le_sum
  intro i _
  have h := mass_push (wedge x y i) p
  simpa only [mass, push, wedge, Finset.sum_sub_distrib, Finset.mul_sum] using h

theorem area_push_le_mixed : area (push p x) (push p y) ≤ mixed p x y := by
  unfold area mixed
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I))]
  apply Finset.sum_le_sum
  intro k _
  have h := mass_push (fun i => x i * push p y k - y i * push p x k) p
  simpa only [mass, push, wedge, Finset.sum_sub_distrib, Finset.sum_mul] using h

theorem area_push : area (push p x) (push p y) ≤ area x y :=
  (area_push_le_mixed x y p).trans (mixed_le x y p)

end Projection

variable {L s t : ℝ}

theorem gap_le_B (hL : 0 < L) : gap x y ≤ B L x y :=
  le_add_of_nonneg_right (div_nonneg (area_nonneg x y) hL.le)

theorem B_nonneg (hL : 0 < L) : 0 ≤ B L x y :=
  (gap_nonneg x y).trans (gap_le_B x y hL)

theorem B_self (L : ℝ) : B L x x = 0 := by simp [B, gap_self, area_self]

theorem B_symm (L : ℝ) : B L x y = B L y x := by
  rw [B, gap_symm x y, area_symm x y, B]

theorem B_le_four (hL : 0 < L) (hx : mass x ≤ L) (hy : mass y ≤ L) :
    B L x y ≤ 4 * L := by
  have a : area x y / L ≤ 2 * L := by
    apply (div_le_iff₀ hL).mpr
    exact (area_le x y).trans (mul_le_mul (by linarith) hy
      (mass_nonneg y) (by positivity))
  unfold B
  linarith [gap_le x y]

theorem B_le_three (hL : 0 < L) (hy : mass y ≤ L) :
    B L x y ≤ 3 * gap x y := by
  have a : area x y / L ≤ 2 * gap x y := by
    apply (div_le_iff₀ hL).mpr
    exact (area_le_gap x y).trans
      (mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) (gap_nonneg x y)))
  unfold B
  linarith

theorem B_tri (hL : 0 < L) :
    B L x z ≤ B L x y + B L y z + 2 * B L x y * B L y z / L := by
  have m := mul_le_mul (gap_le_B x y hL) (gap_le_B y z hL)
    (gap_nonneg y z) (B_nonneg x y hL)
  have a : area x z ≤ area x y + area y z + 2 * B L x y * B L y z := by
    linarith only [area_tri x y z, m]
  have u := add_le_add (gap_tri x y z) (div_le_div_of_nonneg_right a hL.le)
  rw [add_div, add_div] at u
  unfold B at *
  linarith only [u]

theorem B_push [DecidableEq J] (p : I → J) (hL : 0 < L) :
    B L (push p x) (push p y) ≤ B L x y :=
  add_le_add (gap_push x y p) (div_le_div_of_nonneg_right (area_push x y p) hL.le)

theorem f_nonneg (hL : 0 < L) (hs : 0 ≤ s) : 0 ≤ f L s := by
  unfold f
  positivity

theorem f_mono (hL : 0 < L) (hs : 0 ≤ s) (hst : s ≤ t) : f L s ≤ f L t := by
  have ht := hs.trans hst
  rw [f, f, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hst (sq_nonneg L)]

theorem f_le (hL : 0 < L) (hs : 0 ≤ s) : f L s ≤ s := by
  rw [f, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg s]

theorem f_lower (hL : 0 < L) (hs : 0 ≤ s) (hs' : s ≤ 4 * L) : s / 5 ≤ f L s := by
  rw [f, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs' hs]

/-- Scalar identity of line 413 with all denominators justified. -/
theorem f_identity (hL : 0 < L) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f L (s + t + 2*s*t/L) = (f L s + f L t) / (1 + f L s * f L t / L^2) := by
  have den : 0 < 1 + f L s * f L t / L^2 :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg
      (mul_nonneg (f_nonneg hL hs) (f_nonneg hL ht)) (sq_nonneg _))
  rw [eq_div_iff den.ne']
  unfold f
  field_simp
  ring

theorem f_tri (hL : 0 < L) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f L (s + t + 2*s*t/L) ≤ f L s + f L t := by
  have a := f_nonneg hL hs
  have b := f_nonneg hL ht
  have c : 0 ≤ f L s * f L t / L^2 := by positivity
  rw [f_identity hL hs ht, div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (add_nonneg a b) c]

theorem rho_self (L : ℝ) : rho L x x = 0 := by simp [rho, B_self, f]

theorem rho_symm (L : ℝ) : rho L x y = rho L y x := by
  rw [rho, rho, B_symm x y]

theorem rho_nonneg (hL : 0 < L) : 0 ≤ rho L x y := f_nonneg hL (B_nonneg x y hL)

theorem rho_lower (hL : 0 < L) (hx : mass x ≤ L) (hy : mass y ≤ L) :
    gap x y / 5 ≤ rho L x y :=
  (div_le_div_of_nonneg_right (gap_le_B x y hL) (by norm_num : (0:ℝ) ≤ 5)).trans
    (f_lower hL (B_nonneg x y hL) (B_le_four x y hL hx hy))

theorem rho_upper (hL : 0 < L) (hy : mass y ≤ L) :
    rho L x y ≤ 3 * gap x y :=
  (f_le hL (B_nonneg x y hL)).trans (B_le_three x y hL hy)

theorem rho_eq_zero (hL : 0 < L) : rho L x y = 0 ↔ x = y := by
  constructor
  · intro h
    have b := B_nonneg x y hL
    rw [rho, f, div_eq_zero_iff] at h
    have hB : B L x y = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.mp h).resolve_left hL.ne'
      · linarith
    exact (gap_eq_zero x y).mp (le_antisymm ((gap_le_B x y hL).trans hB.le)
      (gap_nonneg x y))
  · rintro rfl
    exact rho_self x L

theorem rho_tri (hL : 0 < L) : rho L x z ≤ rho L x y + rho L y z :=
  (f_mono hL (B_nonneg x z hL) (B_tri x y z hL)).trans
    (f_tri hL (B_nonneg x y hL) (B_nonneg y z hL))

theorem rho_push [DecidableEq J] (p : I → J) (hL : 0 < L) :
    rho L (push p x) (push p y) ≤ rho L x y :=
  f_mono hL (B_nonneg _ _ hL) (B_push x y p hL)

#print axioms wedge_identity
#print axioms area_tri
#print axioms B_tri
#print axioms B_le_four
#print axioms B_le_three
#print axioms f_identity
#print axioms rho_eq_zero
#print axioms area_push
#print axioms rho_tri
#print axioms rho_lower
#print axioms rho_upper
#print axioms rho_push

/-! Histories have newest bit first, as in EdgePrefix.RealTree. -/
abbrev Hist (n : ℕ) := Fin n → Bool
abbrev Price (n : ℕ) := Hist n → ℝ

variable {a b n : ℕ}

/-- Keep the first a chronological bits, dropping the b-a newest. -/
def ancestor (h : a ≤ b) (w : Hist b) : Hist a :=
  fun i => w ⟨b - a + i.val, by omega⟩

def child (w : Hist a) (bit : Bool) : Hist (a+1) :=
  Fin.cons (α := fun _ => Bool) bit w

/-- Convert a row stored by parent and sign, as in RealTree.q. -/
def ofChildren (g : Hist a → Bool → ℝ) : Price (a+1) :=
  fun w => g (Fin.tail w) (w 0)

theorem ofChildren_apply (g : Hist a → Bool → ℝ) (w : Hist a) (bit : Bool) :
    ofChildren g (child w bit) = g w bit := by
  simp [ofChildren, child]

theorem ancestor_child (w : Hist a) (bit : Bool) :
    ancestor (Nat.le_succ a) (child w bit) = w := by
  funext i
  have h : (⟨a+1-a+i.val, by omega⟩ : Fin (a+1)) = i.succ := Fin.ext (by simp; omega)
  simp only [ancestor, h, child, Fin.cons_succ]

theorem sum_children (g : Hist (a+1) → ℝ) :
    ∑ w, g w = ∑ w : Hist a, (g (child w true) + g (child w false)) := by
  rw [← (Fin.consEquiv (n := a) (fun _ => Bool)).sum_comp g,
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Fintype.sum_bool _

theorem ancestor_comp (hab : a ≤ b) (hbn : b ≤ n) :
    ancestor hab ∘ ancestor hbn = ancestor (hab.trans hbn) := by
  funext w i
  unfold Function.comp ancestor
  congr 1
  apply Fin.ext
  simp only
  omega

def project (h : a ≤ b) (u : Price b) : Price a := push (ancestor h) u

theorem push_id [DecidableEq I] : push id x = x := by
  funext i
  simp [push, Finset.sum_filter]

theorem project_self (u : Price n) : project le_rfl u = u := by
  have e : ancestor (le_refl n) = id := by
    funext w i
    unfold ancestor id
    congr 1
    ext
    simp
  rw [project, e, push_id]

theorem project_comp (hab : a ≤ b) (hbn : b ≤ n) (u : Price n) :
    project hab (project hbn u) = project (hab.trans hbn) u := by
  unfold project
  rw [push_comp, ancestor_comp]

/-- The one-step map is exactly the sibling sum in proof.tex line 98. -/
theorem project_children (u : Price (a+1)) (w : Hist a) :
    project (Nat.le_succ a) u w = u (child w true) + u (child w false) := by
  rw [project, push, Finset.sum_filter, sum_children]
  simp [ancestor_child, Finset.sum_add_distrib]

/-- A concrete extension to terminal depth: put all signed mass at a
single descendant of each history. Only the new bits are false. -/
def pad (h : a ≤ n) (w : Hist a) : Hist n := fun i =>
  if hi : n - a ≤ i.val then w ⟨i.val - (n-a), by omega⟩ else false

theorem ancestor_pad (h : a ≤ n) : ancestor h ∘ pad h = id := by
  funext w i
  simp [Function.comp, ancestor, pad]

def extend (h : a ≤ n) (u : Price a) : Price n := push (pad h) u

theorem project_extend (h : a ≤ n) (u : Price a) : project h (extend h u) = u := by
  rw [project, extend, push_comp, ancestor_pad, push_id]

theorem earlier_extend (hab : a ≤ b) (hbn : b ≤ n) (u : Price b) :
    project (hab.trans hbn) (extend hbn u) = project hab u := by
  rw [← project_comp hab hbn, project_extend]

theorem mass_extend (h : a ≤ n) (u : Price a) : mass (extend h u) = mass u := by
  refine le_antisymm (mass_push u (pad h)) ?_
  have H : mass (project h (extend h u)) ≤ mass (extend h u) :=
    mass_push _ (ancestor h)
  rwa [project_extend] at H

/-- Bounded terminal vectors. There is no sign restriction or consistency
requirement between vectors assigned to different times. -/
abbrev Ball (n : ℕ) (L : ℝ) := {u : Price n // mass u ≤ L}

def terminal (h : a ≤ n) (u : Price a) (hu : mass u ≤ L) : Ball n L :=
  ⟨extend h u, (mass_extend h u).le.trans hu⟩

/-- Clamp after n only to totalize Double.View.D on natural depths. -/
def observe (t : ℕ) (u : Ball n L) : Price (min t n) :=
  project (Nat.min_le_right t n) u.val

theorem mass_observe (t : ℕ) (u : Ball n L) : mass (observe t u) ≤ L :=
  (mass_push u.val (ancestor (Nat.min_le_right t n))).trans u.property

theorem observe_comp {r t : ℕ} (h : r ≤ t) (u : Ball n L) :
    project (show min r n ≤ min t n by omega) (observe t u) = observe r u :=
  project_comp _ _ _

def D (t : ℕ) (u v : Ball n L) : ℝ := rho L (observe t u) (observe t v)
def N (t : ℕ) (u v : Ball n L) : ℝ := gap (observe t u) (observe t v)

theorem D_mono (hL : 0 < L) {r t : ℕ} (h : r ≤ t) (u v : Ball n L) :
    D r u v ≤ D t u v := by
  unfold D
  rw [← observe_comp h u, ← observe_comp h v]
  exact rho_push _ _ _ hL

theorem N_mono {r t : ℕ} (h : r ≤ t) (u v : Ball n L) : N r u v ≤ N t u v := by
  unfold N
  rw [← observe_comp h u, ← observe_comp h v]
  exact gap_push _ _ _

theorem D_lower (hL : 0 < L) (t : ℕ) (u v : Ball n L) :
    N t u v ≤ 5 * D t u v := by
  have h := rho_lower _ _ hL (mass_observe t u) (mass_observe t v)
  unfold N D
  linarith only [h]

theorem D_upper (hL : 0 < L) (t : ℕ) (u v : Ball n L) :
    D t u v ≤ 3 * N t u v :=
  rho_upper (observe t u) _ hL (mass_observe t v)

theorem D_at (h : a ≤ n) (u v : Ball n L) :
    D a u v = rho L (project h u.val) (project h v.val) := by
  have aux (k : ℕ) (hk : k ≤ n) (e : k = a) :
      rho L (project hk u.val) (project hk v.val) =
      rho L (project h u.val) (project h v.val) := by subst k; rfl
  exact aux _ (Nat.min_le_right a n) (Nat.min_eq_left h)

theorem N_at (h : a ≤ n) (u v : Ball n L) :
    N a u v = gap (project h u.val) (project h v.val) := by
  have aux (k : ℕ) (hk : k ≤ n) (e : k = a) :
      gap (project hk u.val) (project hk v.val) =
      gap (project h u.val) (project h v.val) := by subst k; rfl
  exact aux _ (Nat.min_le_right a n) (Nat.min_eq_left h)

#print axioms project_children
#print axioms earlier_extend
#print axioms mass_extend
#print axioms D_mono

section Interface

variable (row : ℕ → Ball n L) (depth : ℕ → ℕ) (base last : ℕ)
  (tick : ℕ → ℝ) (curve : ℝ → Ball n L)

def view : Double.View (Ball n L) ℝ := ⟨D, row, depth, base, last⟩
def sampling : Double.Sampling (Ball n L) ℝ := ⟨N, tick, curve⟩

theorem geometry (hL : 0 < L) (low : ∀ i, base ≤ depth i) :
    Double.Geometry (view row depth base last) where
  refl t u := rho_self (observe t u) L
  sym t u v := rho_symm (observe t u) (observe t v) L
  tri t u v w := rho_tri (observe t u) (observe t v) (observe t w) hL
  proj _ _ h u v := D_mono hL h u v
  low := low

theorem sampled (hL : 0 < L) (time : Monotone tick)
    (samples : ∀ i, i ≤ last → row i = curve (tick i)) :
    Double.Sampled (view row depth base last) (sampling tick curve) where
  sym t u v := gap_symm (observe t u) (observe t v)
  tri t u v w := gap_tri (observe t u) (observe t v) (observe t w)
  lower := D_lower hL
  upper := D_upper hL
  time _ _ h := time h
  samples := samples

/-- Fully sampled rows need only temporal order and the minimum-depth
condition. Geometry and sampling estimates are both consequences. -/
theorem sampled_curve (hL : 0 < L) (low : ∀ i, base ≤ depth i) (time : Monotone tick) :
    Double.Geometry (view (curve ∘ tick) depth base last) ∧
    Double.Sampled (view (curve ∘ tick) depth base last) (sampling tick curve) :=
  ⟨geometry _ _ _ _ hL low, sampled _ _ _ _ _ _ hL time (fun _ _ => rfl)⟩

theorem validGrid (hL : 0 < L) (low : ∀ i, base ≤ depth i) :
    Double.Valid (Double.grid (view row depth base last)) :=
  Double.validGrid (geometry _ _ _ _ hL low)

theorem rounded (hL : 0 < L) (time : Monotone tick)
    {scale err u v : ℝ} {trip : Double.Visit (Ball n L)}
    (window : Double.Window (view (curve ∘ tick) depth base last) (sampling tick curve)
      scale err trip u v) :
    Double.RoundTrip (view (curve ∘ tick) depth base last) scale (6 * err) trip :=
  Double.rounded (sampled _ _ _ _ _ _ hL time (fun _ _ => rfl)) window

end Interface

#print axioms geometry
#print axioms sampled
#print axioms sampled_curve
#print axioms validGrid
#print axioms rounded

/-! The endpoint hypotheses used with Double.Sampled. Here d and the
projected charge are computed, not independent numerical inputs. -/
section RetainedDepth
variable {α β scale : ℝ}

def charge (α β : ℝ) (x y : I → ℝ) : I → ℝ :=
  fun i => α * x i - β * y i

def down (u : Price (a+1)) : Price a := project (Nat.le_succ a) u

def jump (u : Price (a+1)) : ℝ :=
  ∑ w : Hist a, |u (child w true) - u (child w false)|

theorem down_apply (u : Price (a+1)) (w : Hist a) :
    down u w = u (child w true) + u (child w false) := project_children u w

theorem down_ofChildren (g : Hist a → Bool → ℝ) (w : Hist a) :
    down (ofChildren g) w = g w true + g w false := by
  rw [down_apply, ofChildren_apply, ofChildren_apply]

theorem jump_ofChildren (g : Hist a → Bool → ℝ) :
    jump (ofChildren g) = ∑ w, |g w true - g w false| := by
  simp only [jump, ofChildren_apply]

theorem down_charge (u v : Price (a+1)) (α β : ℝ) :
    down (charge α β u v) = charge α β (down u) (down v) := by
  funext w
  simp only [down_apply, charge]
  ring

theorem jump_bounds (u : Price (a+1)) :
    jump u ≤ mass u ∧ mass u ≤ jump u + mass (down u) := by
  unfold mass jump
  rw [sum_children, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun _ _ => abs_sub _ _, ?_⟩
  apply Finset.sum_le_sum
  intro w _
  rw [down_apply]
  generalize u (child w true) = c
  generalize u (child w false) = d
  have h1 := abs_add_le (c-d) (c+d)
  have h2 := abs_sub (c-d) (c+d)
  rw [show c-d+(c+d) = 2*c by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h1
  rw [show c-d-(c+d) = -(2*d) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at h2
  linarith

theorem mass_change : |mass x - mass y| ≤ gap x y := by
  unfold mass gap
  simp only [mass, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => abs_abs_sub_abs_le_abs_sub _ _)

theorem mass_scale (c : ℝ) : mass (fun i => c * x i) = |c| * mass x := by
  simp only [mass, abs_mul, Finset.mul_sum]

theorem weighted_change (ha : 0 ≤ α) (hb : 0 ≤ β) :
    |α * mass x - β * mass y| ≤ mass (charge α β x y) := by
  have h := mass_change (fun i => α * x i) (fun i => β * y i)
  rw [mass_scale, mass_scale, abs_of_nonneg ha, abs_of_nonneg hb] at h
  exact h

theorem affine_change (ha : 0 ≤ α) (β : ℝ) :
    |mass (charge α β x y) - α * gap x y| ≤ |α-β| * mass y := by
  have h := mass_change (charge α β x y) (fun i => α * (x-y) i)
  have e : charge α β x y - (fun i => α * (x-y) i) = fun i => (α-β) * y i := by
    funext i
    simp only [Pi.sub_apply, charge]
    ring
  rw [gap, e, mass_scale, mass_scale, abs_of_nonneg ha] at h
  exact h

variable {u v : Price (a+1)}

/-- Data available after normalization and the two discard tests. The
individual loss bound is needed only for the second endpoint. -/
structure Retained (L α β scale : ℝ) (u v : Price (a+1)) : Prop where
  pos : 0 < L
  left : mass u = L
  right : mass v = L
  lo : 1/16 ≤ α
  hi : α ≤ 1/2
  other : 0 ≤ β
  profit : 15 * mass (down (charge α β u v)) < 8 * jump (charge α β u v)
  small : 262144 * (L - mass (down v)) ≤ L
  weighted : α * (L - mass (down u)) + β * (L - mass (down v))
    ≤ jump (charge α β u v) / 15
  lower : scale / 2 < jump (charge α β u v)
  upper : jump (charge α β u v) ≤ scale

namespace Retained
variable (h : Retained L α β scale u v)
include h

theorem jump_pos : 0 < jump (charge α β u v) := by
  linarith only [h.profit, mass_nonneg (down (charge α β u v))]

theorem coeff : L * |α-β| ≤ 3 * jump (charge α β u v) / 5 := by
  have ha : 0 ≤ α := by linarith only [h.lo]
  have e := weighted_change (down u) (down v) ha h.other
  rw [← down_charge, abs_le] at e
  have lu : mass (down u) ≤ L :=
    (mass_push u (ancestor (Nat.le_succ a))).trans h.left.le
  have lv : mass (down v) ≤ L :=
    (mass_push v (ancestor (Nat.le_succ a))).trans h.right.le
  have c := mul_nonneg ha (sub_nonneg.mpr lu)
  have d := mul_nonneg h.other (sub_nonneg.mpr lv)
  rw [← abs_of_pos h.pos, ← abs_mul, abs_le]
  constructor <;> linarith only [e.1, e.2, c, d, h.weighted, h.profit]

/-- Equation (gap), including the intermediate 64 d bound. -/
theorem gap_bounds :
    2 * scale / 5 < gap u v ∧ gap u v ≤ 64 * jump (charge α β u v) ∧
    64 * jump (charge α β u v) ≤ 64 * scale := by
  have e := affine_change u v (show 0 ≤ α by linarith only [h.lo]) β
  rw [h.right, mul_comm, abs_le] at e
  obtain ⟨m, M⟩ := jump_bounds (charge α β u v)
  have ua := mul_le_mul_of_nonneg_right h.hi (gap_nonneg u v)
  have la := mul_le_mul_of_nonneg_right h.lo (gap_nonneg u v)
  exact ⟨by linarith only [m, e.2, h.coeff, ua, h.lower],
         by linarith only [M, e.1, h.coeff, la, h.profit, h.jump_pos],
         by linarith only [h.upper]⟩

end Retained
#print axioms Retained.gap_bounds

/-! Reuse Metric.signedChildren for the third endpoint field of
Double.Window. The list in that theorem is the entire finite layer. -/
private theorem av_eq (r : ℝ) : Metric.av r = |r| := by
  unfold Metric.av
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · exact (abs_of_neg (lt_of_not_ge (by assumption))).symm

private theorem total_eq (g : I → ℝ) :
    Metric.total Finset.univ.toList g = ∑ i, g i := by
  classical
  have H (l : List I) : Metric.total l g = (l.map g).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [Metric.cons, ih, List.map_cons, List.sum_cons]
  rw [H, ← List.sum_toFinset g Finset.univ.nodup_toList, Finset.toList_toFinset]

private def pair (u v : Price (a+1)) (w : Hist a) : Metric.Children ℝ :=
  ⟨u (child w true), u (child w false), v (child w true), v (child w false)⟩

theorem determinant_loss (u v : Price (a+1)) :
    Metric.box Finset.univ.toList Finset.univ.toList
      (fun i j => Metric.detLoss (pair u v i) (pair u v j)) =
    mixed (ancestor (Nat.le_succ a)) u v - area (down u) (down v) := by
  simp only [Metric.box, total_eq, Metric.detLoss, av_eq, Metric.Y, Metric.P, pair]
  unfold mixed area wedge
  rw [sum_children]
  change _ = (∑ w : Hist a, ((∑ j, |u (child w true) * down v j -
    v (child w true) * down u j|) + ∑ j, |u (child w false) * down v j -
    v (child w false) * down u j|)) - _
  simp only [down_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

theorem normalized_gain (u v : Price (a+1)) (dn : jump u = 1)
    (profit : 15 * mass (down u) < 8) (yn : mass v = 1)
    (small : 262143 ≤ 262144 * mass (down v)) :
    1 < 256 * (area u v - area (down u) (down v)) := by
  have r : 256 * Metric.box Finset.univ.toList Finset.univ.toList
      (fun i j => Metric.detLoss (pair u v i) (pair u v j)) > 1 := by
    apply Metric.signedChildren
    · simpa only [total_eq, Metric.d, pair, av_eq, jump] using dn
    · simpa only [total_eq, Metric.P, pair, av_eq, mass, down_apply] using profit
    · rw [mass, sum_children] at yn
      simpa only [total_eq, Metric.norm, pair, av_eq] using yn
    · simpa only [total_eq, Metric.Y, pair, av_eq, mass, down_apply] using small
  rw [determinant_loss] at r
  linarith only [r, mixed_le u v (ancestor (Nat.le_succ a))]

def rescale (c : ℝ) (x : I → ℝ) := fun i => c⁻¹ * x i

theorem down_rescale (u : Price (a+1)) (c : ℝ) :
    down (rescale c u) = rescale c (down u) := by
  funext w
  simp only [down_apply, rescale, mul_add]

theorem mass_rescale {c : ℝ} (hc : 0 < c) : mass (rescale c x) = mass x / c := by
  unfold rescale
  rw [mass_scale, abs_of_pos (inv_pos.mpr hc), div_eq_inv_mul]

theorem jump_rescale (u : Price (a+1)) {c : ℝ} (hc : 0 < c) :
    jump (rescale c u) = jump u / c := by
  simp only [jump, rescale, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc),
    ← Finset.mul_sum, div_eq_inv_mul]

theorem area_rescale {d : ℝ} (hd : 0 < d) (hL : 0 < L) (ha : 0 ≤ α) (β : ℝ) :
    area (rescale d (charge α β x y)) (rescale L y) = α / (d * L) * area x y := by
  have e (i j : I) :
      wedge (rescale d (charge α β x y)) (rescale L y) i j =
      α / (d * L) * wedge x y i j := by
    unfold wedge rescale charge
    field_simp
    ring
  simp only [area, e, abs_mul, abs_of_nonneg (show 0 ≤ α / (d * L) by positivity),
    Finset.mul_sum]

#print axioms normalized_gain

/-- Exact finite-difference estimate. No derivative or intermediate
point is required to compare the two projected distances. -/
theorem f_loss (hL : 0 < L) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 4 * L) :
    t - s ≤ 25 * (f L t - f L s) := by
  have ht0 := hs.trans hst
  have e : (f L t - f L s) * ((L+t) * (L+s)) = (t-s) * L^2 := by
    unfold f
    field_simp
    ring
  have bound : (L+t) * (L+s) ≤ (5*L) * (5*L) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have m := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr (f_mono hL hs hst))
  apply le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
  linarith only [m, e]

namespace Retained
variable (h : Retained L α β scale u v)
include h

theorem area_gain : jump (charge α β u v) <
    256 * α * (area u v / L - area (down u) (down v) / L) := by
  let q := charge α β u v
  let d := jump q
  have hd : 0 < d := h.jump_pos
  have hL := h.pos
  have ha : 0 ≤ α := by linarith only [h.lo]
  have m := normalized_gain (rescale d q) (rescale L v)
    (by rw [jump_rescale _ hd]; exact div_self hd.ne')
    (by
      rw [down_rescale, mass_rescale _ hd, ← mul_div_assoc, div_lt_iff₀ hd]
      exact h.profit)
    (by rw [mass_rescale _ hL, h.right, div_self hL.ne'])
    (by
      rw [down_rescale, mass_rescale _ hL, ← mul_div_assoc, le_div_iff₀ hL]
      linarith only [h.small])
  unfold q at m
  rw [down_rescale, down_rescale, down_charge, area_rescale _ _ hd hL ha,
    area_rescale _ _ hd hL ha] at m
  have e := mul_lt_mul_of_pos_left m hd
  rw [mul_one] at e
  refine lt_of_lt_of_eq e ?_
  field_simp

theorem B_gain : scale / 256 < B L u v - B L (down u) (down v) := by
  have c : gap (down u) (down v) ≤ gap u v :=
    gap_push u v (ancestor (Nat.le_succ a))
  have d : area (down u) (down v) / L ≤ area u v / L :=
    div_le_div_of_nonneg_right (area_push u v (ancestor (Nat.le_succ a))) h.pos.le
  have e := mul_le_mul_of_nonneg_right h.hi (sub_nonneg.mpr d)
  unfold B
  linarith only [c, e, h.area_gain, h.lower]

theorem rho_gain : scale / 6400 < rho L u v - rho L (down u) (down v) := by
  have m : B L (down u) (down v) ≤ B L u v :=
    B_push u v (ancestor (Nat.le_succ a)) h.pos
  have z := f_loss h.pos (B_nonneg _ _ h.pos) m (B_le_four u v h.pos h.left.le h.right.le)
  unfold rho
  linarith only [z, h.B_gain]

/-- All three geometric end conditions of Double.Window and
ShiftGeom.VisitData, for any two terminal extensions at birth a+1. -/
theorem endpoints (hn : a+1 ≤ n) (U V : Ball n L)
    (hu : project hn U.val = u) (hv : project hn V.val = v) :
    2 * scale < 5 * N (a+1) U V ∧ N (a+1) U V ≤ 64 * scale ∧
    scale ≤ 26624 * (D (a+1) U V - D ((a+1)-1) U V) := by
  have ha := (Nat.le_succ a).trans hn
  rw [N_at hn, D_at hn, Nat.add_sub_cancel, D_at ha, ← project_comp (Nat.le_succ a) hn,
    ← project_comp (Nat.le_succ a) hn V.val, hu, hv]
  obtain ⟨lo, hi, hi'⟩ := h.gap_bounds
  refine ⟨by linarith only [lo], hi.trans hi', ?_⟩
  change scale ≤ 26624 * (rho L u v - rho L (down u) (down v))
  linarith only [h.rho_gain, h.jump_pos, h.upper]

theorem terminal_endpoints (hn : a+1 ≤ n) :
    let U := terminal hn u h.left.le
    let V := terminal hn v h.right.le
    2 * scale < 5 * N (a+1) U V ∧ N (a+1) U V ≤ 64 * scale ∧
    scale ≤ 26624 * (D (a+1) U V - D a U V) :=
  h.endpoints hn _ _ (project_extend hn u) (project_extend hn v)

end Retained
end RetainedDepth

#print axioms f_loss
#print axioms Retained.rho_gain
#print axioms Retained.endpoints
#print axioms Retained.terminal_endpoints

end MetricGeom
end

