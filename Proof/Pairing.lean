module

public import Proof.Separate

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
set_option maxHeartbeats 1500000
variable {m n : ℕ}
open scoped Classical
-- q_h(±) is the signed price of the two endpoints at child (h,±).
def q (v : Fin n → Edge m) (p : Price m n) (h : Hist n) (s : Bool) :=
  (v h.1).a * p ((h,s),(v h.1).i) - (v h.1).c * p ((h,s),(v h.1).j)

def project (p : Price m n) (e : Entry m n) : ℝ :=
  ∑ c : Child n, if parent c.1 = some e.1 then p (c,e.2) else 0
def M (p : Price m n) : ℝ := ∑ e, |p e - project p e|
def jump (v : Fin n → Edge m) (p : Price m n) (h : Hist n) :=
  q v p h true - q v p h false
def meanSum (v : Fin n → Edge m) (p : Price m n) (h : Hist n) :=
  q v p h true + q v p h false

theorem combine (v : Fin n → Edge m) (p : Price m n) (h : Hist n) (b : Bool) :
    ∑ i, p ((h,b),i) * coord (v h.1) i = q v p h b := by
  unfold coord q
  simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero]
  simp [mul_comm]

theorem incoming (z p : Price m n) :
    ∑ e, p e * readZ z (parent e.1.1) e.2 = ∑ e, z e * project p e := by
  have one (c : Child n) (i : Fin m) :
      p (c,i) * readZ z (parent c.1) i =
        ∑ k : Child n, z (k,i) * (if parent c.1 = some k then p (c,i) else 0) := by
    cases parent c.1 with
    | none => simp [readZ]
    | some k => simp [readZ,mul_comm]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun e => z e * project p e)]
  simp only [one, project, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem steps (v : Fin n → Edge m) (p : Price m n) (s : Hist n → ℝ) :
    ∑ e : Entry m n, p e * ((s e.1.1 + Signing.sign e.1.2) * coord (v e.1.1.1) e.2) =
      ∑ h, (jump v p h + s h * meanSum v p h) := by
  have one (h : Hist n) (b : Bool) :
      ∑ i, p ((h,b),i) * ((s h + Signing.sign b) * coord (v h.1) i) =
        (s h + Signing.sign b) * q v p h b := by
    rw [← combine v p h b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_bool,one,one]
  simp [Signing.sign, jump, meanSum]
  ring

theorem pairing (v : Fin n → Edge m) (p : Price m n) (x : Box m n) :
    ∑ e, p e * residual v x e =
      (∑ h, (jump v p h + x.2 h * meanSum v p h)) -
      ∑ e, x.1 e * (p e - project p e) := by
  simp only [residual, mul_sub, mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have step := steps v p x.2
  simp only [Finset.sum_add_distrib] at step
  have comm : ∑ e, p e * x.1 e = ∑ e, x.1 e * p e := by simp [mul_comm]
  rw [incoming,comm]
  linarith only [step]
end EdgePrefix.RealTree
