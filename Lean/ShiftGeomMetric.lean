import ShiftGeom
import MetricGeom

noncomputable section
namespace ShiftGeom.Prices
open Steps MetricGeom
variable {n : ℕ} {L : ℝ} {S : Steps}

structure Linear (S : Steps) (n : ℕ) (L : ℝ) where
  positive : 0 < L
  z : ℝ → Ball n L
  first : ∀ x, x ≤ 0 → z x = z 0
  last : ∀ x, pre S.n ≤ x → z x = z (pre S.n)
  same : ∀ i, i < S.n → ∀ x, pre i ≤ x → x ≤ birth i →
    observe i (z x) = observe i (z (pre i))
  affine : ∀ i, i < S.n → ∀ x, birth i ≤ x → x ≤ stop i → ∀ j,
    observe (i+1) (z x) j =
      (stop i - x) * observe (i+1) (z (birth i)) j +
      (x - birth i) * observe (i+1) (z (stop i)) j
  budget : ∀ i, i < S.n → N (i+1) (z (birth i)) (z (stop i)) ≤ S.len i

variable (A : Linear S n L)
theorem change_cost {i : ℕ} (hi : i < S.n) {x y : ℝ} (l : birth i ≤ x)
    (xy : x ≤ y) (h : y ≤ stop i) :
    N (i+1) (A.z x) (A.z y) = (y-x) * N (i+1) (A.z (birth i)) (A.z (stop i)) := by
  have e : observe (i+1) (A.z x) - observe (i+1) (A.z y) =
      fun j => (y-x) * (observe (i+1) (A.z (birth i)) - observe (i+1) (A.z (stop i))) j := by
    funext j
    rw [Pi.sub_apply, Pi.sub_apply, A.affine i hi x l (xy.trans h),
      A.affine i hi y (l.trans xy) h]
    ring
  unfold N gap
  rw [e, mass_scale, abs_of_nonneg (sub_nonneg.mpr xy)]

def walk : Walk (Ball n L) S where
  z := A.z
  N := N
  D := D
  refl r x := rho_self (observe r x) L
  sym r x y := rho_symm (observe r x) (observe r y) L
  tri r x y w := rho_tri (observe r x) (observe r y) (observe r w) A.positive
  proj _ _ h x y := D_mono A.positive h x y
  symN r x y := gap_symm (observe r x) (observe r y)
  triN r x y w := gap_tri (observe r x) (observe r y) (observe r w)
  lower := D_lower A.positive
  upper := D_upper A.positive
  first := A.first
  last := A.last
  hold := by
    intro i hi r x y l xy h d
    by_cases e : x = y
    · subst x
      exact gap_self _
    have xb : x < birth i := lt_of_lt_of_le (lt_of_le_of_ne xy e) h
    have hd : S.depth x < i+1 := by
      unfold Steps.depth
      split
      · omega
      · rw [Nat.floor_lt (by unfold pre at l; linarith [Nat.cast_nonneg (α := ℝ) i])]
        unfold birth pre at xb
        push_cast
        linarith
    have hr : r ≤ i := by omega
    unfold N
    rw [← observe_comp hr, ← observe_comp hr (A.z y),
      A.same i hi x l (xy.trans h), A.same i hi y (l.trans xy) h, gap_self]
  step := by
    intro i hi r x y l xy h d
    apply (N_mono d _ _).trans
    rw [change_cost A hi l xy h, mul_comm (S.len i)]
    exact mul_le_mul_of_nonneg_left (A.budget i hi) (sub_nonneg.mpr xy)

theorem witness {F : Family} {k i : ℕ} {U V : Ball n L} {x y α β : ℝ}
    (side : Bool) (hi : i+1 ≤ n) (hk : k ≤ F.K)
    (start : birth i ≤ x) (ord : x ≤ y) (finish : y ≤ pre S.n)
    (budget : S.value y - S.value (birth i) ≤ F.H * F.b k)
    (first : N (i+1) U (A.z x) ≤ F.b k / 2^84)
    (second : N (i+1) V (A.z y) ≤ F.b k / 2^84)
    (ret : Retained L α β (F.b k) (project hi U.val) (project hi V.val) ∨
      Retained L α β (F.b k) (project hi V.val) (project hi U.val)) :
    S.Witness (walk A) F ⟨k, pre i, x, y, i+1, U, V, side⟩ := by
  have e : 2 * F.b k < 5 * N (i+1) U V ∧ N (i+1) U V ≤ 64 * F.b k ∧
      F.b k ≤ 26624 * (D (i+1) U V - D ((i+1)-1) U V) := by
    rcases ret with a | b
    · exact a.endpoints hi U V rfl rfl
    · have t := b.endpoints hi V U rfl rfl
      unfold N D at t ⊢
      rw [gap_symm (observe (i+1) U), rho_symm (observe (i+1) U),
        rho_symm (observe ((i+1)-1) U)]
      exact t
  exact ⟨hk, ⟨i,rfl,rfl,start,budget⟩,ord,finish,first,second,e.1,e.2.1,e.2.2⟩

theorem from_prices (F : Family) (g : ℕ) (gp : 0 < g)
    (resolution : 2^84 * (16*F.H) ≤ (2:ℝ)^(512*g))
    (ms : List (Mark (Ball n L))) (nd : ms.Nodup)
    (ok : ∀ z ∈ ms, S.Witness (walk A) F z)
    (sep : ∀ z ∈ ms, ∀ y ∈ ms, z ≠ y → z.k = y.k →
      theta * F.b z.k < N (min z.birth y.birth) z.marked y.marked) :
    Cross.tot ms (fun z => F.b z.k) ≤ 2^114 * (g:ℝ) * S.length :=
  (Steps.assemble F (walk A) g gp resolution ms nd ok sep).bound

#print axioms from_prices
#print axioms change_cost
#print axioms walk
#print axioms witness
end ShiftGeom.Prices
end
