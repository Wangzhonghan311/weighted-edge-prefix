import Pairing
noncomputable section
namespace EdgePrefix.RealTree
set_option maxHeartbeats 1250000
variable {m n : ℕ}
def layer (t : Fin n) (x : Hist n → ℝ) : ℝ := ∑ h : Fin t.val → Bool, x ⟨t,h⟩
def d (v : Fin n → Edge m) (p : Price m n) (t : Fin n) : ℝ :=
  layer t (fun h => |jump v p h|)
def D (v : Fin n → Edge m) (p : Price m n) (t : Fin n) : ℝ :=
  layer t (fun h => |meanSum v p h|)
def profit (d D : ℝ) := if 8*d > 15*D then d else 0
def S (v : Fin n → Edge m) (p : Price m n) : ℝ :=
  ∑ t : Fin n, profit (d v p t) (D v p t)

-- No consistency, positive-price or finite-precision restriction.
def PriceGoal : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 1 ≤ n → ∀ (v : Fin n → Edge m) (p : Price m n),
    S v p ≤ bound * M p

def extremal (v : Fin n → Edge m) (p : Price m n) : Box m n :=
  (fun e => if p e - project p e < 0 then -bound else bound,
   fun h => if meanSum v p h < 0 then kappa else -kappa)

theorem inside (v : Fin n → Edge m) (p : Price m n) :
    extremal v p ∈ admissible m n := by
  have hc : 0 ≤ bound := by unfold bound; positivity
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  constructor <;> constructor <;> intro i <;>
    simp only [extremal, hi, Prod.fst_neg,Prod.snd_neg, Pi.neg_apply] <;> split <;> linarith

theorem loss (v : Fin n → Edge m) (p : Price m n) :
    ∑ e, (extremal v p).1 e * (p e - project p e) = bound * M p := by
  unfold M
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [extremal]
  split
  · next h => rw [abs_of_neg h]; ring
  · next h => rw [abs_of_nonneg (le_of_not_gt h)]

theorem localCost (v : Fin n → Edge m) (p : Price m n) (t : Fin n) :
    layer t (fun h => jump v p h + (extremal v p).2 h * meanSum v p h)
      ≤ profit (d v p t) (D v p t) := by
  have control : layer t (fun h => jump v p h + (extremal v p).2 h * meanSum v p h)
      ≤ d v p t - kappa * D v p t := by
    unfold d D layer
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro f _
    have ha := le_abs_self (jump v p ⟨t,f⟩)
    simp only [extremal]
    split
    · next h => rw [abs_of_neg h]; linarith
    · next h => rw [abs_of_nonneg (le_of_not_gt h)]; linarith
  have nn : 0 ≤ D v p t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold kappa at control
  unfold profit
  split <;> linarith

theorem feasible (v : Fin n → Edge m)
    (b : ∀ p : Price m n, S v p ≤ bound*M p) :
    Signing.Tree bound (word v) (fun _ => 0) := by
  apply separation
  intro p
  refine ⟨extremal v p, inside v p,?_⟩
  rw [pairing,loss,Fintype.sum_sigma]
  apply sub_nonpos.mpr
  exact le_trans (Finset.sum_le_sum fun t _ => localCost v p t) (b p)

theorem trees (p : PriceGoal) : TreeGoal :=
  fun m n hm hn v => feasible v (p m n hm hn v)

theorem target (p : PriceGoal) : Target := target_of_trees (trees p)
theorem gap_target (p : PriceGoal) : GapTarget := gap (target p)
#print axioms feasible
#print axioms target
#print axioms gap_target
end EdgePrefix.RealTree
