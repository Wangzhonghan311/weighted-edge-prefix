import HitSliceMetric
import Mathlib.Data.Nat.ModEq

/-! Constants and residue classes of Lemma 7. The count used for
full segments is 2^75 H, a convenient upper bound instead of a ceiling. -/
noncomputable section
namespace HitSlice
open EdgePrefix EdgePrefix.RealTree RunInput ClockPath ShiftGeom.Steps MetricGeom
open CutGeom CutGeom.Scene Cross
open scoped Classical
set_option maxHeartbeats 1200000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L B : ℝ}
  {X : Fin n → Active p L → ℝ} {u : UnitGroup v p L} {a : Allocation p L B X} {E : Type}

def J (T : ℕ) := 512*GridGeom.G T
def ratio (T : ℕ) : ℝ := 2^J T
def limit (H : ℝ) : ℝ := 2^94*H
def quota (T : ℕ) : ℝ := ((T/2:ℕ):ℝ)

variable {T : ℕ} {H : ℝ}

theorem largeH (ht : 2 ≤ T) (eq : H = GridGeom.D T ^ 2) : 1 ≤ H := by
  rw [eq]
  exact one_le_pow₀ (by linarith only [GridGeom.bigD ht])

theorem largeQ (ht : 2 ≤ T) : (2:ℝ)^100 ≤ ratio T :=
  pow_le_pow_right₀ (by norm_num) (by have := GridGeom.g3 ht; unfold J; omega)

theorem gapQ (ht : 2 ≤ T) (eq : H = GridGeom.D T ^ 2) :
    10000000 * (2:ℝ)^78 * (1+T) * (1+limit H) * (1+101*mult H) ≤ ratio T := by
  have hp := largeH ht eq
  have hT : (T:ℝ) ≤ (2:ℝ)^(GridGeom.G T) := by
    have bound : (T:ℝ) ≤ (2:ℝ)^(Nat.clog 2 T) := by
      exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) T
    exact bound.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have hH : H ≤ (2:ℝ)^(48*GridGeom.G T) := by
    apply le_trans _ (GridGeom.upperK ht)
    rw [eq,GridGeom.K]
    exact pow_le_pow_right₀ (by linarith only [GridGeom.bigD ht]) (by decide)
  have one : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have h1 : (1:ℝ)+T ≤ 2^(1+GridGeom.G T) := by rw [pow_add]; linarith only [one,hT]
  have h2 : 1+limit H ≤ 2^(95+48*GridGeom.G T) := by
    rw [pow_add]; unfold limit; linarith only [hp,hH]
  have h3 : 1+101*mult H ≤ 2^(83+48*GridGeom.G T) := by
    rw [pow_add]; unfold mult; linarith only [hp,hH]
  have hn : 0 ≤ H := zero_le_one.trans hp
  calc
    _ ≤ (2:ℝ)^102 * 2^(1+GridGeom.G T) * 2^(95+48*GridGeom.G T) * 2^(83+48*GridGeom.G T) :=
      mul_le_mul (mul_le_mul (mul_le_mul (by norm_num) h1 (by positivity) (by positivity))
        h2 (by unfold limit; positivity) (by positivity)) h3
          (by unfold mult; positivity) (by positivity)
    _ ≤ ratio T := by
      rw [← pow_add,← pow_add,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have := GridGeom.g3 ht
      unfold J
      omega

theorem params (ht : 2 ≤ T) (eq : H = GridGeom.D T ^ 2) :
    Height.Params (quota T) radius (GridGeom.G T : ℝ) (T:ℝ) (mult H) (limit H) (ratio T) := by
  have hn : 0 ≤ H := zero_le_one.trans (largeH ht eq)
  refine ⟨?_,by norm_num [radius],?_,by positivity,by unfold mult; positivity,
    by unfold limit; positivity,by unfold ratio; positivity,gapQ ht eq⟩
  · unfold quota; exact_mod_cast (show 1 ≤ T/2 by omega)
  · exact_mod_cast (show 1 ≤ GridGeom.G T by have := GridGeom.g3 ht; omega)

theorem size (big : 1 ≤ H) : 2*Marks.theta + 2*H ≤ mult H * Marks.theta := by
  unfold Marks.theta mult
  linarith only [big]

theorem wide (ht : 2 ≤ T) (big : 1 ≤ H) :
    3*width H + 500 ≤ (10*H - 2*radius)*ratio T := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (largeQ ht) (by unfold radius; linarith))
  unfold width mult radius
  linarith only [big]

theorem classCount (T : ℕ) :
    (Height.countR (List.range (J T)) : ℝ) = 512*(GridGeom.G T : ℝ) := by
  have eq (k : ℕ) : tot (List.range k) (fun _ => (1:ℝ)) = k := by
    induction k with
    | zero => simp
    | succ k h => rw [List.range_succ,totalAppend,h]; simp
  rw [Height.countR,eq,J,Nat.cast_mul]
  norm_num

def index (L y : ℝ) : ℕ :=
  if h : ∃ i : ℕ, L/2^i = y then h.choose else 0

theorem atIndex (u : UnitGroup v p L) (A : Ends v p L) :
    index L (sizeAt u A) = expAt u A.1 := by
  have h : ∃ i : ℕ, L/2^i = sizeAt u A := ⟨expAt u A.1,rfl⟩
  rw [index,dite_eq_left h]
  have e : L/2^h.choose = L/2^expAt u A.1 := h.choose_spec
  apply (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  exact mul_left_cancel₀ u.1.ne' (by
    have t := (div_eq_div_iff (by positivity) (by positivity)).mp e
    exact t.symm)

theorem exp_lt {A C : Ends v p L} (sm : sizeAt u C < sizeAt u A) :
    expAt u A.1 < expAt u C.1 := by
  by_contra! h
  exact sm.not_ge (div_le_div_of_nonneg_left u.1.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h))

theorem scaled {A C : Ends v p L} {j : ℕ} (h : j + expAt u A.1 ≤ expAt u C.1) :
    2^j*sizeAt u C ≤ sizeAt u A := by
  unfold sizeAt scaleAt
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = L*2^(j+expAt u A.1) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) u.1.le

theorem dyadic {A C : Ends v p L} (sm : sizeAt u C < sizeAt u A) :
    2*sizeAt u C ≤ sizeAt u A := by
  simpa using scaled (u := u) (A := A) (C := C) (j := 1) (by have := exp_lt sm; omega)

namespace Batch
variable (b : Batch u a E) (k : b.Grid)
local notation "M" => Ends v p L
local notation "R" => Active p L
local notation "G" => b.scene k
local notation "P" => b.motion k
local notation "Z" => b.distances

def home (T : ℕ) (e : E) := index L (b.be e) % J T

theorem residue (valid : ∀ A ∈ b.marks, b.be (b.uses A) = sizeAt u A)
    (A : M) (ma : A ∈ b.marks) (C : M) (mc : C ∈ b.marks)
    (same : b.home T (b.uses A) = b.home T (b.uses C)) (sm : sizeAt u C < sizeAt u A) :
    ratio T * sizeAt u C ≤ sizeAt u A := by
  rw [home,home,valid A ma,valid C mc,atIndex,atIndex] at same
  have lt := exp_lt sm
  have dv : J T ∣ expAt u C.1 - expAt u A.1 := (Nat.modEq_iff_dvd' lt.le).mp same
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  exact scaled (j := J T) (by omega)

theorem projection (ht : 2 ≤ T) (big : 1 ≤ b.H) (fit : b.Fit) :
    (G).Projection (ratio T) (P) (Z) Marks.theta := by
  have q := largeQ ht
  refine ⟨by norm_num [distances,radius],by norm_num [distances,radius,Marks.theta],
    by norm_num [distances,radius],?_,by linarith only [q],?_,?_,wide ht big,?_,?_,?_⟩
  · change 0 ≤ width b.H
    unfold width mult; linarith only [big]
  · change 200 ≤ radius*ratio T
    unfold radius; linarith only [q]
  · change 0 ≤ 10*b.H - 2*radius
    unfold radius; linarith only [big]
  · intro A ma C mc ac e _
    exact via' (b.order k ma mc ac) (ballAt u A) (b.price e) (ballAt u C)
  · intro C mc A ma e _ ac
    have ord := b.order k ma mc ac
    have pair := tri (timeAt C) (b.price e) (ballAt u C) (b.price (b.uses C))
    rw [symN _ (b.price e) (ballAt u C)] at pair
    have pair' := pair.trans (add_le_add le_rfl (fit C mc))
    exact ⟨(via ord (ballAt u A) (b.price e) _).trans
        ((add_le_add le_rfl pair').trans_eq (add_assoc _ _ _).symm),
      (via' ord (ballAt u A) _ (b.price e)).trans
        ((add_le_add le_rfl pair').trans_eq (add_assoc _ _ _).symm)⟩
  · intro C mc A ma l e _ ac
    have pair := tri (timeAt C) (b.price e) (ballAt u C) (b.price (b.uses C))
    rw [symN _ (b.price e) (ballAt u C)] at pair
    exact (via (b.order k ma mc ac) ((a.path l).z (start A)) (b.price e) _).trans
      ((add_le_add le_rfl (pair.trans (add_le_add le_rfl (fit C mc)))).trans_eq
        (add_assoc _ _ _).symm)

#print axioms params
#print axioms residue
#print axioms projection
end Batch
end HitSlice
