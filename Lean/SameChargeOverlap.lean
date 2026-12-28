import SameChargeCells

/-! The multiplicity concerns supports of merged labels. No measure is
assigned to a plateau; even a single common instant is counted. -/
noncomputable section
namespace SameCharge
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom VisitSplit Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

namespace Stage
variable (q : Stage u) {e c : Ends v p L} {l j : Active p L} {x y : ℝ}

open ShiftGeom.Steps (pre)

variable {s : Finset (Ends v p L)} {b f : Label p L}

def countBound : ℕ := 1 + ⌈(2:ℝ)^91 * q.d⌉₊

theorem count_le : (q.countBound : ℝ) ≤ 2^94 * q.h := by
  have pos := mul_nonneg (show (0:ℝ) ≤ 2^91 by norm_num) q.dpos.le
  have ceil := Nat.ceil_lt_add_one pos
  rw [countBound,Nat.cast_add,Nat.cast_one]
  linarith only [q.dlarge,q.dh,ceil]

/-- At a fixed scale and row, the grid positions in a closed length
window [z,z+D b] form a subset of at most 1 + ceil(2^91 D) bins. -/
theorem count_window (s : Finset (Ends v p L)) (l : Active p L) (w z : ℝ)
    (F : Finset (Label p L))
    (cover : ∀ b ∈ F, b ∈ q.events s ∧ b.row = l ∧ q.price b = w ∧
      z ≤ q.right b ∧ q.right b ≤ z + q.d*w) : F.card ≤ q.countBound := by
  by_cases ne : F.Nonempty
  · obtain ⟨b,hb,least⟩ := exists_min_image F Event.cell ne
    let f := fun a : Label p L => a.cell - b.cell
    apply le_trans _ (card_range q.countBound).le
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨_,_,wa,_,up⟩ := cover a ha
      obtain ⟨_,_,wb,lo,_⟩ := cover b hb
      have wp : 0 < w := (dy_pos q.r.scales.pos _).trans_eq wb
      have c := mul_le_mul_of_nonneg_right (Nat.le_ceil ((2:ℝ)^91*q.d)) wp.le
      unfold right left pitch at lo up
      rw [wa] at up
      rw [wb] at lo
      have h : (a.cell : ℝ) ≤ (b.cell : ℝ) + (⌈(2:ℝ)^91*q.d⌉₊ : ℝ) := by
        apply le_of_mul_le_mul_right _ wp
        linarith only [lo,up,c]
      have ae : a.cell ≤ b.cell + ⌈(2:ℝ)^91*q.d⌉₊ := by exact_mod_cast h
      apply mem_range.mpr
      unfold f countBound
      omega
    · intro a ha c hc eq
      obtain ⟨ma,ra,sa,_⟩ := cover a ha
      obtain ⟨mc,rc,sc,_⟩ := cover c hc
      have mina := least a ha
      have minc := least c hc
      unfold f at eq
      exact q.unique_bin ma mc (ra.trans rc.symm)
        (dy_inj q.r.scales.pos (sa.trans sc.symm)) (by omega)
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp

/-- The original, unthinned association. -/
def linked (s : Finset (Ends v p L)) (e : Ends v p L) (b : Label p L) : Prop :=
  e ∈ (RoundSample.cells q s q.keys).family.marks ∧
    (RoundSample.cells q s q.keys).family.link e b

theorem linked_window (h : q.linked s e b) :
    b ∈ q.events s ∧ q.price b = sizeAt u e ∧
      q.valAt b.row (ClockPath.start e) ≤ q.right b ∧
      q.right b ≤ q.valAt b.row (ClockPath.start e) + q.d*q.price b := by
  obtain ⟨hm,l,hl,rfl⟩ := h
  have mem : e ∈ RoundSample.light q s := mem_toList.mp hm
  have event : q.key e l ∈ q.events s :=
    (RoundSample.cells q s q.keys).candidate.mpr ⟨e,mem,l,hl,rfl⟩
  have he := (mem_filter.mp mem).2
  change q.key e l ∈ q.events s ∧ q.price (q.key e l) = sizeAt u e ∧
    q.valAt l (ClockPath.start e) ≤ q.right (q.key e l) ∧
    q.right (q.key e l) ≤ q.valAt l (ClockPath.start e) + q.d*q.price (q.key e l)
  have eq : q.valAt l (q.stamp (q.key e l)) = q.right (q.key e l) :=
    (q.stamp_spec event).2.1
  have inside : q.Inside e l (q.stamp (q.key e l)) := by
    apply q.inside_key he hl
    rw [eq]
    exact ⟨lt_add_of_pos_right _ (q.pitch_pos _),le_rfl⟩
  have a := q.active inside
  refine ⟨event,q.key_price e l,(q.mono l a.begin_at).trans_eq eq,?_⟩
  rw [q.key_price,← eq]
  have cost := a.upper
  unfold lag at cost
  linarith only [cost]

/-- Any subfamily of distinct labels whose user hulls contain the same
instant. Equality of the prices, not an exponent hypothesis, suffices. -/
theorem overlap (s : Finset (Ends v p L)) (l : Active p L) (w x : ℝ)
    (F : Finset (Label p L))
    (cover : ∀ b ∈ F, q.price b = w ∧ b.row = l ∧
      ∃ e c, q.linked s e b ∧ q.linked s c b ∧ ClockPath.start e ≤ x ∧ x ≤ ClockPath.start c) :
    (F.card : ℝ) ≤ 2^94 * q.h := by
  apply le_trans _ q.count_le
  apply Nat.cast_le.mpr
  apply q.count_window s l w (q.valAt l x) F
  intro b hb
  obtain ⟨scale,row,e,c,le',lc,ex,xc⟩ := cover b hb
  obtain ⟨mem,_,_,bd⟩ := q.linked_window le'
  have lo := (q.linked_window lc).2.2.1
  rw [row,scale] at bd
  rw [row] at lo
  exact ⟨mem,row,scale,(q.mono l xc).trans lo,bd.trans (add_le_add (q.mono l ex) le_rfl)⟩

#print axioms count_window
#print axioms linked_window
#print axioms overlap
end Stage
end SameCharge
