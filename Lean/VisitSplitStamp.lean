import VisitSplitGrid

/-! Synchronize the adjusted and early clocks at a merged label. A single
fraction of one physical step, including the 3B tail, works on both. -/
noncomputable section
namespace VisitSplit
open GridGeom AltGrid
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ}

theorem read_step (L : Fin n → ℝ) (f : Fin (n+1) → ℝ) (hn : ∀ i, 0 ≤ L i)
    (i : Fin n) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ L i) :
    Linear.read L f (Linear.atTime L i.castSucc + x) - Linear.read L f (Linear.atTime L i.castSucc) =
      Linear.slope L f i * x := by
  have mid : Linear.atTime L i.castSucc + x ≤ Linear.atTime L i.succ := by
    rw [Linear.next]; exact add_le_add_right hi _
  have start : Linear.atTime L i.castSucc ≤ Linear.atTime L i.castSucc + x :=
    le_add_of_nonneg_right lo
  have mono := Linear.mono L hn
  unfold Linear.read
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · unfold Linear.used
    rw [min_eq_left mid,min_eq_right start,min_eq_left (start.trans mid),min_self]
    ring
  · intro j _ ne
    unfold Linear.used
    rcases lt_or_gt_of_ne ne with h|h
    · have le := mono (show j.succ ≤ i.castSucc from h)
      have le' := (mono (Fin.castSucc_le_succ j)).trans le
      rw [min_eq_right (le.trans start),min_eq_right (le'.trans start),
        min_eq_right le,min_eq_right le',sub_self]
    · have le := mid.trans (mono (show i.succ ≤ j.castSucc from h))
      have le' := le.trans (mono (Fin.castSucc_le_succ j))
      rw [min_eq_left le',min_eq_left le,min_eq_left (start.trans le'),
        min_eq_left (start.trans le),sub_self,sub_self,sub_self]
  · simp

def nextCost (L : Fin n → ℝ) (B : ℝ) (t : Fin (n+1)) :=
  if h : t.val < n then L ⟨t.val,h⟩ else 3*B

variable {H : Type} [Fintype H] {q : Table n H} {z : Event H}
  {t : Fin (n+1)} {a : ℝ} {w : Visit n H}

/-- The two coordinates are lengths on one row at one physical instant.
The maximal full time handles all zero-length plateaus. -/
structure Located (q : Table n H) (z : Event H) (t : Fin (n+1)) (a : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 1
  last : ∀ v, Linear.atTime (q.L z.row) v ≤ q.data.right z → v ≤ t
  adjusted : Linear.atTime (q.L z.row) t + nextCost (q.L z.row) q.top t * a = q.data.right z
  early : Linear.atTime (earlyL q z.early z.row) t +
    nextCost (earlyL q z.early z.row) q.top t * a = position q z

theorem locate (h : q.History) (base : 0 < q.top) (ik : z.early ≤ q.late)
    {x : ℝ} (st : Stamp q z t x) : ∃ a, Located q z t a := by
  have nn := h.nonneg z.row
  let A := q.L z.row
  let E := earlyL q z.early z.row
  let F := Linear.atTime A
  let P := Linear.atTime E
  have here : F t + x = q.data.right z := st.here
  have c : coord q z.early z.row (F t) = P t := full h ik _ t
  have small : F t ≤ F (Fin.last n) := Linear.mono A nn (Fin.le_last t)
  by_cases ht : t.val < n
  · let i : Fin n := ⟨t.val,ht⟩
    have ti : t = i.castSucc := Fin.ext rfl
    have lt : x < A i := st.step i ti
    have pos := st.nn.trans_lt lt
    have eq (L : Fin n → ℝ) : nextCost L q.top t = L i := by
      rw [nextCost,dite_eq_left ht]
    refine ⟨x / A i,div_nonneg st.nn pos.le,(div_le_one pos).mpr lt.le,st.last,?_,?_⟩
    · rw [eq]
      change F t + A i * (x / A i) = _
      rw [mul_div_cancel₀ _ pos.ne',here]
    · rw [eq]
      change P t + E i * (x / A i) = coord q z.early z.row (q.data.right z)
      have inside : F t + x ≤ F (Fin.last n) := by
        apply le_trans _ (Linear.mono A nn (Fin.le_last i.succ))
        unfold F
        rw [ti,Linear.next]; exact add_le_add_right lt.le _
      have diff := read_step A P nn i st.nn lt.le
      rw [← ti] at diff
      have slope : Linear.slope A P i = E i / A i := by
        unfold Linear.slope P
        rw [Linear.next,add_sub_cancel_left]
      rw [slope] at diff
      have start : Linear.read A P (F t) = P t := by
        unfold coord at c
        rw [min_eq_left small,sub_self,add_zero] at c
        exact c
      rw [← here,coord,min_eq_left inside,sub_self,add_zero]
      change P t + E i * (x / A i) = Linear.read A P (F t + x)
      change Linear.read A P (F t + x) - Linear.read A P (F t) = E i / A i * x at diff
      rw [start] at diff
      rw [show E i * (x / A i) = E i / A i * x by ring]
      linarith only [diff]
  · have fin : t = Fin.last n := Fin.ext (by simp; omega)
    have pos : 0 < 3*q.top := mul_pos (by norm_num) base
    have eq (L : Fin n → ℝ) : nextCost L q.top t = 3*q.top := by
      rw [nextCost,dite_eq_right ht]
    refine ⟨x / (3*q.top),div_nonneg st.nn pos.le,(div_le_one pos).mpr (st.tail fin),st.last,?_,?_⟩
    · rw [eq,mul_div_cancel₀ _ pos.ne']; exact here
    · rw [eq,mul_div_cancel₀ _ pos.ne']
      change P t + x = coord q z.early z.row (q.data.right z)
      have end_le : F (Fin.last n) ≤ F t + x := by rw [fin]; exact le_add_of_nonneg_right st.nn
      rw [← here,coord,min_eq_right end_le,Linear.tail _ _ nn end_le]
      unfold coord at c
      rw [min_eq_left small,sub_self,add_zero] at c
      rw [fin] at c ⊢
      change P (Fin.last n) + x = Linear.read A P (F (Fin.last n)) + (F (Fin.last n) + x - F (Fin.last n))
      rw [show Linear.read A P (F (Fin.last n)) = P (Fin.last n) from c]
      ring

theorem Located.follows (loc : Located q z t a) (h : q.History)
    (hv : w ∈ q.visits) (li : Linked q w z) : w.time ≤ t := by
  apply loc.last
  rw [li.row]
  have left := (Data.placement h.paths (h.origin w (h.chosen w hv))).1
  exact ((le_add_of_nonneg_right (h.paths.wpos w.exponent).le).trans left).trans li.subsequent

#print axioms read_step
#print axioms locate
#print axioms Located.follows
end VisitSplit
end
