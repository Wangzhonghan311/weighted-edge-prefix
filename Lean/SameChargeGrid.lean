import SameChargeScales

/-! Pricing the union of all winning grid cells, before thinning. A
position is charged once per row, exponent and cell, independently
of how many marks selected it. -/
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
def slot (b : Label p L) := HitSlice.index L (q.price b) % HitSlice.J q.T

theorem slot_mem (b : Label p L) : q.slot b ∈ range (HitSlice.J q.T) :=
  mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (by decide) (ClockPath.rank_pos q.t2)))

theorem representative (hb : b ∈ q.events s) (row : b.row = l)
    (fit : q.left b < y ∧ y ≤ q.right b) :
    ∃ e, q.Inside e l (q.atLen l y) ∧ q.price b = sizeAt u e ∧ q.slot b = q.residue e := by
  obtain ⟨e,inside,ix⟩ := q.for_event hb row fit
  have w : q.price b = sizeAt u e := by
    rw [price,ix]
    exact q.r.scales.dyadic e.1
  exact ⟨e,inside,w,by rw [slot,w,HitSlice.atIndex]; rfl⟩

theorem per_slot (s : Finset (Ends v p L)) (l : Active p L) (y : ℝ)
    (F : Finset (Label p L)) (k : ℕ)
    (valid : ∀ b ∈ F, b ∈ q.events s ∧ b.row = l ∧ (q.left b < y ∧ y ≤ q.right b) ∧ q.slot b = k) :
    F.card ≤ 12 := by
  have pick (b : ↥F) :
      ∃ e, q.Inside e l (q.atLen l y) ∧ q.price b.val = sizeAt u e ∧ q.slot b.val = q.residue e :=
    let r := valid b.val b.property
    q.representative r.1 r.2.1 r.2.2.1
  choose rep inside scale cls using pick
  have unique (a : ↥F) (_ : a ∈ (univ : Finset ↥F)) (c : ↥F) (_ : c ∈ (univ : Finset ↥F))
      (eq : sizeAt u (rep a) = sizeAt u (rep c)) : a = c := by
    obtain ⟨ma,ra,fa,_⟩ := valid a.val a.property
    obtain ⟨mc,rc,fc,_⟩ := valid c.val c.property
    have priceEq := (scale a).trans (eq.trans (scale c).symm)
    exact Subtype.ext (q.one_cell ma mc (ra.trans rc.symm)
      (dy_inj q.r.scales.pos priceEq) fa fc)
  have home (a : ↥F) : q.residue (rep a) = k :=
    (cls a).symm.trans (valid a.val a.property).2.2.2
  have h := q.stack univ rep (fun b _ => inside b) unique
    (fun a _ c _ => (home a).trans (home c).symm)
  rwa [card_univ,Fintype.card_coe] at h

def onLine (s : Finset (Ends v p L)) (l : Active p L) :=
  (q.events s).filter fun b => b.row = l

theorem per_point (s : Finset (Ends v p L)) (l : Active p L) (y : ℝ) :
    ((q.onLine s l).filter fun b => q.left b < y ∧ y ≤ q.right b).card ≤
      HitSlice.J q.T * 12 := by
  let F := (q.onLine s l).filter fun b => q.left b < y ∧ y ≤ q.right b
  have map : Set.MapsTo q.slot (F : Set (Label p L)) (↑(range (HitSlice.J q.T))) :=
    fun b _ => q.slot_mem b
  rw [card_eq_sum_card_fiberwise map]
  calc
    _ ≤ ∑ _k ∈ range (HitSlice.J q.T), 12 := by
      apply sum_le_sum
      intro k _
      apply q.per_slot s l y _ k
      intro b hb
      obtain ⟨inF,cls⟩ := mem_filter.mp hb
      obtain ⟨on,fit⟩ := mem_filter.mp inF
      exact ⟨(mem_filter.mp on).1,(mem_filter.mp on).2,fit,cls⟩
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem price_eq (b : Label p L) :
    q.price b = 2^91 * (q.right b - q.left b) := by
  rw [right,add_sub_cancel_left,pitch]
  exact (mul_div_cancel₀ _ (by norm_num : (2:ℝ)^91 ≠ 0)).symm

theorem row_total (s : Finset (Ends v p L)) (l : Active p L) :
    ∑ b ∈ q.onLine s l, q.price b ≤
      2^91 * ((HitSlice.J q.T * 12 : ℕ) : ℝ) * (q.a.schedule l).length := by
  have fit (b) (hb : b ∈ q.onLine s l) :
      0 ≤ q.left b ∧ q.left b ≤ q.right b ∧ q.right b ≤ (q.a.schedule l).length := by
    obtain ⟨mem,row⟩ := mem_filter.mp hb
    rw [← row]
    exact q.fits mem
  have nn := (q.val_nn l 0).trans (q.val_bound l 0)
  have h := pack _ _ _ _ _ nn fit (q.per_point s l)
  calc
    _ = 2^91 * ∑ b ∈ q.onLine s l, (q.right b - q.left b) := by
      rw [mul_sum]
      exact sum_congr rfl (fun b _ => q.price_eq b)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem budget (s : Finset (Ends v p L)) :
    (∑ b ∈ q.events s, q.price b) ≤ 2^107 * (G q.T : ℝ) * RealTree.budget p L q.r.B := by
  have rows := sum_le_sum (s := univ) (fun l _ => q.row_total s l)
  have map : Set.MapsTo Event.row (q.events s : Set (Label p L)) (↑(univ : Finset (Active p L))) :=
    fun _ _ => mem_univ _
  unfold onLine at rows
  rw [sum_fiberwise_of_maps_to map,← mul_sum] at rows
  have nn : 0 ≤ (2:ℝ)^91 * ((HitSlice.J q.T * 12 : ℕ) : ℝ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  apply (rows.trans (mul_le_mul_of_nonneg_left q.total nn)).trans
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) (G q.T)) (RoundSample.W_pos q.r)
  simp only [HitSlice.J,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [pos]

theorem gridOK (s : Finset (Ends v p L)) : RoundSample.GridOK q s q.keys :=
  ⟨fun _ _ _ _ => rfl,fun e _ l _ => q.key_price e l,q.budget s⟩

/-- The remaining hypothesis here is solely the deterministic transfer on
a nonempty selection, with the precise labels and weights of this grid. -/
theorem diagOK {C : Type} {pick : Ends v p L → Ends v p L}
    (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (tr : RoundSample.LightGeometry q s q.keys C) :
    ∃ a : RoundSample.Diag n L (Label p L) C,
      Rounds.DiagOK a (1/(q.U:ℝ)) (RealTree.budget p L q.r.B) (G q.T:ℝ) ∧
        q.r.diagonal s q.i = a.heavy + a.light :=
  RoundSample.stage q s sel q.keys (q.gridOK s) tr

#print axioms per_point
#print axioms budget
#print axioms gridOK
#print axioms diagOK
end Stage
end SameCharge
