import MixOverlapClock
import RoundSampleLinks
noncomputable section
namespace MixOverlap
open EdgePrefix EdgePrefix.RealTree GridGeom RunInput
open scoped Classical
set_option maxHeartbeats 1500000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}
  (q : SameCharge.Stage u) (s : Finset (Ends v p L)) (j : ℕ)

/-- The larger hull of all potential users also lies in the early-clock support. -/
theorem covered {e : Event (Active p L)} {x : ℝ}
    (h : (RoundSample.off q.r s q.i j).covers e x) :
    AltGrid.supports (q.r.tables s j) e (coordinate q e.row x) := by
  obtain ⟨A,_,C,_,la,lc,lo,hi⟩ := h
  obtain ⟨w,hw,lw,aw⟩ := linked q (s := s) (j := j) (A := A) (e := e) la
  obtain ⟨v',_,lv,cv⟩ := linked q (s := s) (j := j) (A := C) (e := e) lc
  exact ⟨w,hw,lw,aw.le.trans (monotone q e.row lo),
    (monotone q e.row hi).trans (cv.ge.trans lv.start)⟩

/-- Arbitrary sets of representatives, before retaining a subfamily.
A nonempty support supplies the real pair of rounds and the late history. -/
theorem multiplicity_sharp (l : Active p L) (y x : ℝ) (F : Finset (Event (Active p L)))
    (cover : ∀ e ∈ F, e ∈ (RoundSample.off q.r s q.i j).labels ∧
      (RoundSample.off q.r s q.i j).price e = y ∧ e.row = l ∧
      (RoundSample.off q.r s q.i j).covers e x) :
    F.card ≤ 1 + ⌈4*q.h⌉₊ := by
  by_cases ne : F.Nonempty
  · obtain ⟨e,he⟩ := ne
    obtain ⟨A,ma,_⟩ := (cover e he).2.2.2
    have mem : A ∈ q.r.mixSet s q.i j := Finset.mem_toList.mp ma
    obtain ⟨ij,hj⟩ := q.r.mix_order s mem
    have rank : (q.r.tables s j).T q.i = q.T := by
      change (q.r.tests (min q.i j)).T = _
      rw [min_eq_left ij.le]
      rfl
    have eq : (D ((q.r.tables s j).T q.i))^2 = q.h := by rw [rank]; rfl
    rw [← eq]
    apply card (q.r.history s hj) q.i l y (coordinate q l x)
    intro a ha
    obtain ⟨pair,scale,row,sup⟩ := cover a ha
    have active := covered q s j sup
    rw [row] at active
    exact ⟨pair,row,scale,active⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.card_empty]
    exact Nat.zero_le _

theorem multiplicity :
    RoundSample.Multiplicity q (RoundSample.off q.r s q.i j) Event.row := by
  intro l y x F cover
  exact (Nat.cast_le.mpr (multiplicity_sharp q s j l y x F cover)).trans
    (within_limit (HitSlice.largeH q.t2 rfl))

#print axioms covered
#print axioms multiplicity_sharp
#print axioms multiplicity
end MixOverlap
