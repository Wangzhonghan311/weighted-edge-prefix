import SameChargeWitness
import VisitSplitCover
noncomputable section
namespace SameCharge
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom VisitSplit Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

variable (r : Plan u) {s : Finset (Ends v p L)} {pick : Ends v p L → Ends v p L}
  {i : ℕ} {e c : Ends v p L} {l : Active p L} {x : ℝ}

def start (i : ℕ) (l : Active p L) (e : Ends v p L) := clock r i l (whenAt r e l)
def width (i : ℕ) (e : Ends v p L) := 2 * mesh (rank r i) (sizeAt u e)
def stopAt (i : ℕ) (l : Active p L) (e : Ends v p L) := start r i l e + width r i e

theorem fit (hi : i ≤ r.last) (l : Active p L) (e : Ends v p L) :
    0 ≤ start r i l e ∧ start r i l e ≤ stopAt r i l e ∧ stopAt r i l e ≤ (r.raw i).rowLength l := by
  have ht := rank_ge r i hi
  have bp := (size_bounds u e).1
  have h := raw_history r hi
  have mo := Linear.mono _ (h.nonneg l)
  have nn := mo (Fin.zero_le (whenAt r e l))
  rw [Linear.first] at nn
  refine ⟨nn,le_add_of_nonneg_right (mul_nonneg (by norm_num) (mesh_pos ht bp).le),?_⟩
  exact add_le_add (mo (Fin.le_last _)) ((twice_mesh ht bp).trans
    ((r.scales.upper e.1).trans (by change r.B ≤ 3*r.B; linarith only [r.scales.top])))

theorem window (hi : i ≤ r.last) (hm : r.Medium e) (he : r.first e = i)
    (hl : l ∈ group r e) (cover : start r i l e < x ∧ x ≤ stopAt r i l e) :
    Window (rank r i) ((r.raw i).data.radius l x i) (sizeAt u e) := by
  have h := raw_history r hi
  have bp := (size_bounds u e).1
  have ht := rank_ge r i hi
  have prior := (r.first_spec e).2.2.1
  unfold Plan.Medium at hm
  rw [he] at hm prior
  have pass := (passed r he hl).2
  have delta := abs_le.mp (h.paths.last l (by simp [Table.data])
    _ _ (fit r hi l e).1 cover.1.le (cover.2.trans (fit r hi l e).2.2))
  have eq : (r.raw i).data.radius l (start r i l e) (r.raw i).data.j =
      (r.tests i).R (whenAt r e l) l := h.full l _ le_rfl _
  rw [eq] at delta
  change -(x - start r i l e) ≤ (r.raw i).data.radius l x i - _ ∧
      (r.raw i).data.radius l x i - _ ≤ x - start r i l e at delta
  have len : x ≤ start r i l e + 2 * mesh (rank r i) (sizeAt u e) := cover.2
  have dpos : 0 ≤ D (rank r i) := by linarith only [bigD ht]
  have gap : 8*mesh (rank r i) (sizeAt u e) + Data.threshold (num r i) (sizeAt u e)
      ≤ Data.threshold (r.tests i).T (sizeAt u e) := Data.gap ht bp
  constructor
  · have lo : 4 * mesh (rank r i) (sizeAt u e) ≤ (r.raw i).data.radius l x i := by
      linarith only [pass.lowers,delta.1,gap,prior,len,mesh_pos ht bp]
    have a := mul_le_mul_of_nonneg_left lo
      (show 0 ≤ (2:ℝ)^113*(G (rank r i) : ℝ)^2 by positivity)
    have key := mesh_id ht (sizeAt u e)
    unfold cost at key
    linarith only [a,key]
  · have a := mul_le_mul_of_nonneg_left (Data.threshold_le bp (num r i)) dpos
    have b := mul_le_mul_of_nonneg_right (bigK ht) bp.le
    change (r.tests i).R _ _ ≤ (K (rank r i) + 192) * _ at hm
    linarith only [pass.raises,a,b,hm,len,delta.2,twice_mesh ht bp,bp,mul_nonneg dpos bp.le]

theorem tiny (hi : i ≤ r.last) (e : Ends v p L) : width r i e ≤ sizeAt u e / 2^112 := by
  have h := rank_ge r i hi
  have bp := (size_bounds u e).1
  have g := Data.gap h bp
  have nn := RunInput.threshold_pos bp (rank r i / 2)
  unfold width
  linarith only [g,nn,threshold bp (rank r i),mesh_pos h bp]

theorem unique_at (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (hi : i ≤ r.last) (he : e ∈ s) (hc : c ∈ s) (le' : l ∈ group r e) (lc : l ∈ group r c)
    (be : start r i l e < x ∧ x ≤ stopAt r i l e)
    (bc : start r i l c < x ∧ x ≤ stopAt r i l c)
    (eq : sizeAt u e = sizeAt u c) (ord : timeAt e ≤ timeAt c) : e = c := by
  by_contra ne
  have sep := sel.sep e he c hc ne eq ord
  have ta : timeAt e ≤ (whenAt r e l).val := (passed r rfl le').1
  have tb : timeAt c ≤ (whenAt r c l).val := (passed r rfl lc).1
  have dist := move_abs r hi l ta (ord.trans tb)
  have bound : |start r i l c - start r i l e| ≤ sizeAt u e / 2^112 := by
    have sm := tiny r hi c
    rw [← eq] at sm
    unfold stopAt at be bc
    exact abs_le.mpr ⟨by linarith only [be.1,bc.2,sm],
      by linarith only [bc.1,be.2,tiny r hi e]⟩
  have mid := dist.trans (mul_le_mul_of_nonneg_left bound (by norm_num))
  have ac := (MetricGeom.N_mono ord _ _).trans (near r lc)
  rw [← eq,Marks.N_symm] at ac
  have d := ntri (timeAt e) (ballAt u e) (Z u (whenAt r e l) l) (ballAt u c)
  have f := ntri (timeAt e) (Z u (whenAt r e l) l) (Z u (whenAt r c l) l) (ballAt u c)
  unfold Marks.theta at sep
  linarith only [sep,d,f,near r le',mid,ac,(size_bounds u e).1]

def onRow (s : Finset (Ends v p L)) (i : ℕ) (l : Active p L) :=
  (r.midSet s i).filter (fun e => l ∈ group r e)

theorem row_pay (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (hi : i ≤ r.last) (l : Active p L) :
    ∑ e ∈ onRow r s i l, width r i e ≤
      ((128*G (rank r i) : ℕ) : ℝ) * (r.raw i).rowLength l := by
  have nn : 0 ≤ (r.raw i).rowLength l :=
    (raw_history r hi).paths.nonneg l (by simp [Table.data])
  have pk := pack (onRow r s i l) (start r i l) (stopAt r i l) _ (128*G (rank r i))
    nn (fun e _ => fit r hi l e)
  simp only [stopAt,add_sub_cancel_left] at pk
  apply pk
  intro x
  let N := 128*G (rank r i)
  have hn : 0 < N := by unfold N G; omega
  apply le_trans _ (card_range N).le
  apply card_le_card_of_injOn (fun e => r.idx e.1 % N)
  · exact fun e _ => mem_range.mpr (Nat.mod_lt _ hn)
  intro a ha b hb key
  obtain ⟨ma,xa⟩ := mem_filter.mp ha
  obtain ⟨mb,xb⟩ := mem_filter.mp hb
  obtain ⟨ea,la⟩ := mem_filter.mp ma
  obtain ⟨eb,lb⟩ := mem_filter.mp mb
  obtain ⟨sa,qa,ia⟩ := mem_filter.mp ea
  obtain ⟨sb,qb,ib⟩ := mem_filter.mp eb
  have wa := window r hi qa ia la xa
  have wb := window r hi qb ib lb xb
  rw [show sizeAt u a = _ from (r.scales.dyadic a.1).symm] at wa
  rw [show sizeAt u b = _ from (r.scales.dyadic b.1).symm] at wb
  have ix := slot_unique (rank_ge r i hi) r.scales.pos wa wb key
  have eq : sizeAt u a = sizeAt u b := by
    unfold sizeAt
    rw [← r.scales.dyadic,← r.scales.dyadic,ix]
  rcases le_total (timeAt a) (timeAt b) with ab|ba
  · exact unique_at r sel hi sa sb la lb xa xb eq ab
  · exact (unique_at r sel hi sb sa lb la xb xa eq.symm ba).symm

#print axioms window
#print axioms unique_at
#print axioms row_pay
theorem medium (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (hi : i ≤ r.last) :
    r.medium s i ≤ 2^126 * RealTree.budget p L r.B *
      ((G (rank r i) : ℝ)^3 * (1 / (num r i : ℝ))) := by
  have npos : (0:ℝ) < num r i := by exact_mod_cast num_pos r i hi
  have ht := rank_ge r i hi
  have debit : ∑ l, ∑ e ∈ onRow r s i l, width r i e =
      (num r i : ℝ) * ∑ e ∈ r.midSet s i, width r i e := by
    unfold onRow
    simp_rw [sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro e he
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      group_card r e i (mem_filter.mp he).2.2]
  have rows := sum_le_sum (s := univ) (fun l _ => row_pay r sel hi l)
  rw [debit,← mul_sum] at rows
  have len : (∑ l, (r.raw i).rowLength l) ≤ 32*RealTree.budget p L r.B := by
    rw [← Table.sum_rows]
    exact (Table.total_length (r.raw i)).trans_le (r.run.grid_length i hi)
  have costEq : cost (rank r i) * (∑ e ∈ r.midSet s i, width r i e) = 2*r.medium s i := by
    unfold Plan.medium Zmarks
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro e _
    rw [width,mul_left_comm,mesh_id ht]
  have b := rows.trans (mul_le_mul_of_nonneg_left len (by positivity))
  have a := mul_le_mul_of_nonneg_left b (show 0 ≤ cost (rank r i) from mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2^115) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  rw [mul_left_comm,costEq,Nat.cast_mul] at a
  rw [← mul_assoc,← mul_div_assoc,mul_one,le_div_iff₀ npos]
  unfold cost at a
  norm_num at a
  linarith only [a]

theorem medium_table (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (hi : i ∈ r.ids) :
    r.medium s i ≤ 2^126 * RealTree.budget p L r.B *
      (((r.tables s i).data.g : ℝ)^3 * (1 / ((r.tables s i).U : ℝ))) := by
  have h : (r.tables s i).T i = rank r i := by
    change (r.tests (min i i)).T = _
    rw [min_self]; rfl
  change r.medium s i ≤ 2^126 * RealTree.budget p L r.B *
    ((G ((r.tables s i).T i) : ℝ)^3 * (1 / (((r.tables s i).T i / 2 : ℕ) : ℝ)))
  rw [h]
  exact medium r sel (r.mem_ids.mp hi)

#print axioms medium_table
end SameCharge
