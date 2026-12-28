module

public import Proof.RealTree

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
set_option maxHeartbeats 1200000
variable {m n : ℕ}

theorem cont (v : Fin n → Edge m) : Continuous (residual v) := by
  refine continuous_pi (fun ⟨⟨h,b⟩,i⟩ => ?_)
  change Continuous (fun x : Box m n => readZ x.1 (parent h) i +
    (x.2 h + Signing.sign b) * coord (v h.1) i - x.1 ((h,b),i))
  cases parent h <;> simp only [readZ] <;> fun_prop

theorem imageConvex (v : Fin n → Edge m) :
    Convex ℝ (residual v '' admissible m n) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  have mix {l z w u : ℝ} (l1 : l ≤ z) (l2 : l ≤ w) (u1 : z ≤ u) (u2 : w ≤ u) :
      l ≤ a*z+b*w ∧ a*z+b*w ≤ u := by
    constructor
    · calc
        l = (a+b)*l := by rw [hab,one_mul]
        _ ≤ _ := by rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left l1 ha) (mul_le_mul_of_nonneg_left l2 hb)
    · calc
        _ ≤ (a+b)*u := by rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left u1 ha) (mul_le_mul_of_nonneg_left u2 hb)
        _ = u := by rw [hab,one_mul]
  have fst := fun i => mix (hx.1.1 i) (hy.1.1 i) (hx.2.1 i) (hy.2.1 i)
  have snd := fun i => mix (hx.1.2 i) (hy.1.2 i) (hx.2.2 i) (hy.2.2 i)
  refine ⟨a • x + b • y, ⟨⟨fun i => (fst i).1, fun i => (snd i).1⟩,
    ⟨fun i => (fst i).2,fun i => (snd i).2⟩⟩, ?_⟩
  funext e
  obtain ⟨⟨h,s⟩,i⟩ := e
  have rel : readZ (a • x.1 + b • y.1) (parent h) i =
      a*readZ x.1 (parent h) i + b*readZ y.1 (parent h) i := by
    cases parent h <;> simp [readZ,smul_eq_mul]
  simp only [Pi.add_apply,Pi.smul_apply,residual,rel,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -(Signing.sign s * coord (v h.1) i) * hab

theorem representation {I : Type} [Fintype I] (f : StrongDual ℝ (I → ℝ)) :
    ∃ p : I → ℝ, ∀ z, f z = ∑ i, p i * z i := by
  classical
  let unit : I → I → ℝ := fun i j => if i=j then 1 else 0
  refine ⟨fun i => f (unit i),fun z => ?_⟩
  have h : (∑ i, z i • unit i) = z := by
    funext j
    simp [Finset.sum_apply,unit,smul_eq_mul,mul_ite]
  calc
    f z = f (∑ i, z i • unit i) := congrArg f h.symm
    _ = _ := by simp [map_sum,smul_eq_mul,mul_comm]

theorem separation (v : Fin n → Edge m)
    (dual : ∀ p : Price m n, ∃ x ∈ admissible m n, ∑ e, p e * residual v x e ≤ 0) :
    Signing.Tree bound (word v) (fun _ => 0) := by
  classical
  have hz : (0 : Price m n) ∈ residual v '' admissible m n := by
    by_contra no
    have hcompact : IsCompact (admissible m n) := isCompact_Icc
    obtain ⟨f,u,h0,hf⟩ := geometric_hahn_banach_point_closed (imageConvex v)
      (hcompact.image (cont v)).isClosed no
    obtain ⟨p,fp⟩ := representation f
    obtain ⟨x,hx,hneg⟩ := dual p
    have hpos := hf _ ⟨x,hx,rfl⟩
    rw [fp] at hpos
    rw [map_zero] at h0
    exact (not_lt_of_ge hneg) (h0.trans hpos)
  obtain ⟨x,hx,eq⟩ := hz
  exact tree v x hx eq
end EdgePrefix.RealTree
