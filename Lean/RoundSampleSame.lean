import RoundSampleOff
import SameChargeStop

/-! The diagonal uses the union of all winning cells. A key can serve
several marks but it has a single row, so different completed rows of
one mark cannot collapse to the same key. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds
open scoped Classical
set_option maxHeartbeats 1500000

variable {M E H C T J X D τ : Type}

structure Cells (M H E : Type) where
  light : Finset M
  done : M → Finset H
  key : M → H → E
  row : E → H
  weight : M → ℝ
  price : E → ℝ
  U : ℕ

namespace Cells
variable (a : Cells M H E)

def candidates := a.light.biUnion (fun x => (a.done x).image (a.key x))

def family : Family M E where
  marks := a.light.toList
  labels := a.candidates.toList
  link x e := ∃ h ∈ a.done x, a.key x h = e
  weight := a.weight
  price := a.price
  U := a.U

theorem candidate {e : E} :
    e ∈ a.candidates ↔ ∃ x ∈ a.light, ∃ h ∈ a.done x, a.key x h = e := by
  simp only [candidates,Finset.mem_biUnion,Finset.mem_image]

theorem enter {x : M} {h : H} (hx : x ∈ a.light) (hh : h ∈ a.done x) :
    a.key x h ∈ a.family.labels ∧ a.family.link x (a.key x h) :=
  ⟨Finset.mem_toList.mpr (a.candidate.mpr ⟨x,hx,h,hh,rfl⟩),h,hh,rfl⟩

theorem enough (rows : ∀ x ∈ a.light, ∀ h ∈ a.done x, a.row (a.key x h) = h)
    (many : ∀ x ∈ a.light, a.U ≤ 4*(a.done x).card) :
    a.family.Enough 4 := by
  intro x hx
  have mx : x ∈ a.light := Finset.mem_toList.mp hx
  let F := a.family.labels.filter (fun e => decide (a.family.link x e))
  have bd : (a.done x).card ≤ F.toFinset.card := by
    apply Finset.card_le_card_of_injOn (a.key x)
    · intro h hh
      obtain ⟨mem,rel⟩ := a.enter mx hh
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem,decide_eq_true rel⟩)
    · intro h hh k hk eq
      exact (rows x mx _ hh).symm.trans ((congrArg a.row eq).trans (rows x mx _ hk))
  exact (many _ mx).trans (Nat.mul_le_mul_left _ (bd.trans (List.toFinset_card_le F)))

/-- For the actual stopping construction the required count is supplied
by the stopping rule, even with simultaneous completions. -/
theorem stopped [LinearOrder τ] (s : M → Bool → Finset H) (finish : M → Bool → H → τ)
    (winner : M → Bool) (time : M → τ)
    (st : ∀ x ∈ a.light, SameCharge.Stopped (s x) (finish x) a.U (winner x) (time x))
    (done : ∀ x ∈ a.light, a.done x =
      SameCharge.doneAt (s x (winner x)) (finish x (winner x)) (time x))
    (rows : ∀ x ∈ a.light, ∀ h ∈ a.done x, a.row (a.key x h) = h) :
    a.family.Enough 4 :=
  a.enough rows (fun x hx => by rw [done x hx]; exact (st x hx).enough)

theorem used_row {l : List E} {e : E} (he : e ∈ a.family.used l) :
    ∃ x ∈ a.light, ∃ hx : x ∈ a.family.hits l,
      a.family.pick l x hx = e ∧ ∃ h ∈ a.done x, a.key x h = e := by
  obtain ⟨x,hx,rfl⟩ := a.family.mem_used.mp he
  exact ⟨x, Finset.mem_toList.mp ((a.family.mem_hits.mp hx).1), hx, rfl,
    (a.family.assigned l x hx).2⟩

theorem cost (hu : 0 < a.U) (nn : ∀ x ∈ a.light, 0 ≤ a.weight x)
    (scale : ∀ x ∈ a.light, ∀ h ∈ a.done x, a.price (a.key x h) = a.weight x) :
    avg a.family.draw a.family.draw.y ≤ (1/(a.U:ℝ)) * ∑ e ∈ a.candidates, a.price e := by
  rw [← tot_toList]
  apply a.family.cost hu
  intro e he
  obtain ⟨x,hx,h,hh,rfl⟩ := a.candidate.mp (Finset.mem_toList.mp he)
  exact (nn x hx).trans (scale x hx h hh).symm.le

theorem hit (hu : 0 < a.U) (nn : ∀ x ∈ a.light, 0 ≤ a.weight x)
    (enough : a.family.Enough 4) :
    (∑ x ∈ a.light, a.weight x) ≤ 5 * avg a.family.draw a.family.draw.z := by
  rw [← tot_toList]
  exact a.family.quarter hu (fun x hx => nn x (Finset.mem_toList.mp hx)) enough

/-- Heavy charges are separate. The light mass, expected price and
actual samples are computed from the same winning cells. -/
def diagonal (rs : List (Double.Row D T J X ℝ)) (len heavy : ℝ)
    (pieces : List E → Pieces C ℝ) : Diagonal D T J X (Outcome E) C ℝ where
  rs := rs
  theta := 1 / 2^72
  d := a.family.draw
  p t := pieces t.1
  U := a.U
  length := len
  heavy := heavy
  light := ∑ x ∈ a.light, a.weight x

theorem diagOK (rs : List (Double.Row D T J X ℝ)) (len heavy W g : ℝ)
    (pieces : List E → Pieces C ℝ)
    (hu : 0 < a.U)
    (cert : ∀ t ∈ rs, Double.Certified (1 / 2^72) g t)
    (perturb : tot rs Double.Row.length ≤ 4*len)
    (length : len ≤ 8*W)
    (twice : (a.U:ℝ) * heavy ≤ 2 * tot rs Double.bill)
    (nn : ∀ x ∈ a.light, 0 ≤ a.weight x)
    (rows : ∀ x ∈ a.light, ∀ h ∈ a.done x, a.row (a.key x h) = h)
    (scale : ∀ x ∈ a.light, ∀ h ∈ a.done x, a.price (a.key x h) = a.weight x)
    (many : ∀ x ∈ a.light, a.U ≤ 4*(a.done x).card)
    (budget : (∑ e ∈ a.candidates, a.price e) ≤ 2^107*g*W)
    (tr : ∀ l : List E, l.Sublist a.candidates.toList →
        Slices (pieces l) (tot (a.family.hits l) a.weight)
          (tot (a.family.used l) a.price) g (1/(a.U:ℝ)) W 1) :
    DiagOK (a.diagonal rs len heavy pieces) (1/(a.U:ℝ)) W g := by
  refine ⟨?_,?_,?_,cert,perturb,length,twice,a.family.probability hu,
    a.family.total,a.hit hu nn (a.enough rows many),?_,?_⟩
  · change (1:ℝ) ≤ a.U
    exact_mod_cast hu
  · change 1 / (a.U:ℝ) * a.U = 1
    exact div_mul_cancel₀ _ (by positivity)
  · change (2:ℝ)^72 * (1/2^72) = 1
    norm_num
  · exact (a.cost hu nn scale).trans (mul_le_mul_of_nonneg_left budget (rate hu).1)
  · intro t ht
    exact tr t.1 (sub ht)

#print axioms enough
#print axioms stopped
#print axioms used_row
#print axioms diagOK
end Cells
end RoundSample
end

