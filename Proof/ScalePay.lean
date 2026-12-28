module

public import Proof.MarksJoin
public import Proof.SiblingPayPlan

@[expose] public section

noncomputable section
namespace EdgePrefix.RealTree
open scoped Classical
set_option maxHeartbeats 2000000
variable {m n k : ℕ} {v : Fin n → Edge m} {p : Price m n} {L b : ℝ}

def SingleBill : Prop :=
  ∀ {m n k : ℕ} {v : Fin n → Edge m} {p : Price m n} {L b : ℝ}
    (u : UnitGroup v p L) (f : Ends v p L → Ends v p L) (g : Fin k → Slice v p L),
    StrictMono (fun i => (g i).val) →
    0 ≤ b → (∀ i, d v p (g i).val ≤ b) →
    ∀ M : Finset (Ends v p L), (∀ i c, f (g i,c) ∈ M) →
    (∑ i, d v p (g i).val) / 15 ≤
      4096 * (2^40 * (M.card : ℝ) * b + (∑ i, err u f (g i)) +
        Real.sqrt ((M.card : ℝ) * b * ∑ i, d v p (g i).val))

def payLabel (f : Ends v p L → Ends v p L) (e : Ends v p L) :=
  Marks.weight Finset.univ (fun t : Slice v p L => d v p t.val)
    (fun t => (t,true)) (fun t => (t,false)) f e

theorem payLower (u : UnitGroup v p L) {s : Finset (Ends v p L)} {f : Ends v p L → Ends v p L}
    (h : Marks.Selection timeAt (sizeAt u) (ballAt u) s f) (e : Ends v p L) (he : e ∈ s) :
    sizeAt u e ≤ 2 * payLabel f e := by
  have low : sizeAt u e/2 < d v p e.1.val := (scale_spec u e.1).1
  have use : f (e.1,true) = e ∨ f (e.1,false) = e := by
    obtain ⟨t,c⟩ := e
    cases c
    · exact Or.inr (h.fix _ he)
    · exact Or.inl (h.fix _ he)
  have le : d v p e.1.val ≤ payLabel f e :=
    Marks.le_weight (i:=e.1) (d:= fun t : Slice v p L => d v p t.val) (pick:=f) (left:= fun t => (t,true)) (right:= fun t => (t,false)) (a:=e) (Finset.mem_univ _) use
  linarith

theorem combineBill {D W E B : ℝ} (dp : 0 ≤ D) (ep : 0 ≤ E)
    (bp : 0 ≤ B) (bl : B ≤ 2*W)
    (ineq : D / 15 ≤ 4096 * (2^40 * B + E + Real.sqrt (B*D))) :
    D ≤ 2^62*(W+E) := by
  have cost : 4096 * Real.sqrt (B*D) ≤ D/30 + 125829120*B := by
    have h := sq_nonneg (Real.sqrt D - 61440 * Real.sqrt B)
    rw [Real.sqrt_mul bp] 
    nlinarith only [h,Real.sq_sqrt dp,Real.sq_sqrt bp]
  norm_num at ineq ⊢
  linarith only [ineq,ep,bp,bl,cost]

theorem scaleBill (single : SingleBill) (u : UnitGroup v p L)
    {s : Finset (Ends v p L)} {f : Ends v p L → Ends v p L}
    (h : Marks.Selection timeAt (sizeAt u) (ballAt u) s f)
    (b : ℝ) (hb : 0 ≤ b) :
    let T := Finset.univ.filter (fun t => scaleAt u t = b)
    let M := s.filter (fun e => sizeAt u e = b)
    (∑ t ∈ T, d v p t.val) ≤ 2^62*((∑ e ∈ M, payLabel f e) + ∑ t ∈ T, err u f t) := by
  intro T M
  let iso := T.orderIsoOfFin rfl
  let g : Fin T.card → Slice v p L := fun i => (iso i).val
  have hg : StrictMono (fun i => (g i).val) := fun _ _ hi => iso.strictMono hi
  have hs (i) : scaleAt u (g i) = b := (Finset.mem_filter.mp (iso i).property).2
  have hu (i) : d v p (g i).val ≤ b := (scale_spec u (g i)).2.trans_eq (hs i)
  have hm (i c) : f (g i,c) ∈ M :=
    Finset.mem_filter.mpr ⟨h.mem _,(h.scale _).trans (hs i)⟩
  have eq (w : Slice v p L → ℝ) : (∑ i, w (g i)) = ∑ t ∈ T, w t :=
    (Equiv.sum_comp iso.toEquiv (fun e => w e.val)).trans (Finset.sum_coe_sort T w)
  have b0 := single u f g hg hb hu M hm
  rw [eq (fun t => d v p t.val),eq (err u f)] at b0
  rw [mul_assoc ((2:ℝ)^40)] at b0
  refine combineBill ?_ ?_ (mul_nonneg (Nat.cast_nonneg M.card) hb) ?_ b0
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact Finset.sum_nonneg fun _ _ => MetricGeom.gap_nonneg _ _
  · rw [← nsmul_eq_mul,← Finset.sum_const,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨mem,eqb⟩ := Finset.mem_filter.mp he
    exact eqb.symm.le.trans (payLower u h e mem)
theorem all_scales (single : SingleBill) : TerminalClaim := by
  intro m n v p L u s f h
  let R := Finset.univ.image (scaleAt u)
  have ht : ∀ i ∈ Finset.univ, scaleAt u i ∈ R := fun i hi => Finset.mem_image_of_mem _ hi
  have he : ∀ e ∈ s, sizeAt u e ∈ R := fun e _ => ht e.1 (Finset.mem_univ _)
  have hp (b : ℝ) (hb : b ∈ R) : 0 ≤ b := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
    exact (size_bounds u (t,true)).1.le
  have r := Finset.sum_le_sum (s:=R) fun b hb => scaleBill single u h b (hp b hb)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to ht,
      Finset.sum_fiberwise_of_maps_to he,Finset.sum_fiberwise_of_maps_to ht] at r
  exact r
end EdgePrefix.RealTree
