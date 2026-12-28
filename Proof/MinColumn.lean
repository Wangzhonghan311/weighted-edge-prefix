module

public import Proof.GramTrace
public import Proof.StaticGeom

@[expose] public section

noncomputable section
namespace BadColumns
open Matrix
set_option maxHeartbeats 1600000
variable {P : Type} {n k : ℕ} (C : Matrix P (Fin n) ℝ)
def sq (z : Fin n → ℝ) : ℝ := ∑ i, (z i)^2
def Fits (t : Fin n) (z : Fin n → ℝ) :=
  C *ᵥ z = 0 ∧ ∀ i, i ≤ t → z i = if i=t then 1 else 0

theorem feasible_column (t : Fin n) (h : ¬badAt C t) :
    ∃ z, Fits C t z ∧ sq z ≤ StaticGeom.cap := by
  obtain ⟨x,hx,rep,small⟩ := not_not.mp h
  refine ⟨Pi.single t 1 - x,⟨?_,?_⟩,?_⟩
  · rw [mulVec_sub,mulVec_single_one,rep,sub_self]
  · intro i hi
    simp [Pi.single_apply,hx i hi]
  · have e (i : Fin n) : (((Pi.single t 1 : Fin n → ℝ) - x) i)^2 =
        (if t=i then 1 else 0) + (x i)^2 := by
      by_cases ht : i = t
      · subst i; simp [hx t le_rfl]
      · simp [ht,Ne.symm ht]
    unfold sq
    simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact add_le_add_right small _

theorem minimum (t : Fin n) (h : ¬badAt C t) :
    ∃ z, Fits C t z ∧ sq z ≤ StaticGeom.cap ∧ ∀ y, Fits C t y → sq z ≤ sq y := by
  have hc : IsClosed {z | Fits C t z} := by
    unfold Fits
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · refine isClosed_eq ?_ continuous_const
      apply continuous_pi
      intro e
      simp only [Matrix.mulVec,dotProduct]
      fun_prop
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
  let box := Set.Icc (fun _ : Fin n => (-2:ℝ)) (fun _ => (2:ℝ))
  have inbox (x : Fin n → ℝ) (hx : sq x ≤ StaticGeom.cap) : x ∈ box := by
    have sm : ∀ i, (x i)^2 ≤ 2 := by
      intro i
      have e : (x i)^2 ≤ sq x := Finset.single_le_sum (f:=fun j => (x j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      exact (e.trans hx).trans (by norm_num [StaticGeom.cap,StaticGeom.sigma])
    constructor <;> intro i <;> dsimp <;> nlinarith [sm i]
  obtain ⟨w,hw,cw⟩ := feasible_column C t h
  have compact : IsCompact (box ∩ {z | Fits C t z}) := isCompact_Icc.inter_right hc
  have cont : Continuous (sq (n:=n)) := by unfold sq; fun_prop
  obtain ⟨z,hz,lo⟩ := compact.exists_isMinOn ⟨w,inbox w cw,hw⟩ cont.continuousOn
  have cut : sq z ≤ StaticGeom.cap := (lo (show w ∈ box ∩ {z | Fits C t z}
    from ⟨inbox w cw,hw⟩)).trans cw
  refine ⟨z,hz.2,cut,?_⟩
  intro y hy
  rcases le_total (sq y) StaticGeom.cap with le|le
  · exact lo ⟨inbox y le,hy⟩
  · exact cut.trans le
theorem future_orthogonal {t : Fin n} (x y : Fin n → ℝ)
    (fit : Fits C t x) (lo : ∀ z, Fits C t z → sq x ≤ sq z)
    (ker : C *ᵥ y = 0) (later : ∀ i, i ≤ t → y i = 0) :
    ∑ i, x i * y i = 0 := by
  let a := ∑ i, x i * y i
  let b := sq y
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => sq_nonneg _
  have pos : 0 < b+1 := by linarith
  let r := -a/(b+1)
  have ok : Fits C t (x + r • y) := by
    constructor
    · rw [mulVec_add,mulVec_smul,ker,smul_zero,add_zero,fit.1]
    · intro i hi
      simp [later i hi,fit.2 i hi]
  have exp : sq (x + r • y) = sq x + 2*r*a + r^2*b := by
    unfold a b sq
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have e : r*(b+1) = -a := div_mul_cancel₀ _ pos.ne'
  have h := lo _ ok
  rw [exp] at h
  have rr : r = 0 := by
    by_contra ne
    nlinarith only [h,congrArg (fun c : ℝ => r*c) e,sq_pos_of_ne_zero ne,
      mul_nonneg (sq_nonneg r) hb]
  change a = 0
  rw [rr,zero_mul] at e
  linarith

theorem buildU (g : Fin k → Fin n) (hg : StrictMono g) (good : ∀ j, ¬badAt C (g j)) :
    ∃ U : StaticGeom.MatrixU n k,
      (∀ t j, t ≤ g j → StaticGeom.correction g U t j = 0) ∧
      (∀ i j, i ≠ j → ∑ t, U t i * U t j = 0) ∧
      (∀ i, ∑ t, (U t i)^2 ≤ StaticGeom.cap) ∧
      ∀ e j, StaticGeom.composed (C e) U j = 0 := by
  choose x fit cap lo using fun i => minimum C (g i) (good i)
  have orth (i j : Fin k) (lt : i < j) : ∑ t, x i t * x j t = 0 := by
    refine future_orthogonal C _ _ (fit i) (lo i) (fit j).1 ?_
    intro t ht
    have e := lt_of_le_of_lt ht (hg lt)
    rw [(fit j).2 t e.le,ite_eq_right e.ne]
  refine ⟨fun t i => x i t,?_,?_,cap,?_⟩
  · intro t j le
    simp only [StaticGeom.correction,(fit j).2 t le,eq_comm (a:=t) (b:=g j),sub_self]
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact orth i j h
    · simpa only [mul_comm] using orth j i h
  · intro e j
    exact congrFun (fit j).1 e
end BadColumns
