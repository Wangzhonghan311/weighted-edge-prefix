import SameChargeBall
import RoundSampleStage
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

abbrev Label (p : Price m n) (L : ℝ) := Event (Active p L)

def initialLen (e : Ends v p L) (l : Active p L) := q.valAt l (q.visit (q.center e) l)
def key (e : Ends v p L) (l : Active p L) : Label p L :=
  ⟨l,q.r.idx e.1,q.i,⌊q.initialLen e l / (sizeAt u e / 2^91)⌋₊ + 5⟩
def price (b : Label p L) := dy q.r.b b.n
def pitch (b : Label p L) := q.price b / 2^91
def left (b : Label p L) := (b.cell : ℝ)*q.pitch b
def right (b : Label p L) := q.left b + q.pitch b
def keys : RoundSample.Keys u (Label p L) := ⟨q.key, Event.row, q.price⟩
def events (s : Finset (Ends v p L)) := (RoundSample.cells q s q.keys).candidates

variable {s : Finset (Ends v p L)} {b f : Label p L}

theorem key_price (e : Ends v p L) (l : Active p L) : q.price (q.key e l) = sizeAt u e :=
  q.r.scales.dyadic _

theorem event_mem (hb : b ∈ q.events s) :
    ∃ e ∈ s, q.Light e ∧ b.row ∈ q.doneRows e ∧ q.key e b.row = b := by
  obtain ⟨e,he,l,hl,rfl⟩ := (RoundSample.cells q s q.keys).candidate.mp hb
  obtain ⟨ms,lt⟩ := mem_filter.mp he
  exact ⟨e,ms,lt,hl,rfl⟩

theorem val_nn (l : Active p L) (x : ℝ) : 0 ≤ q.valAt l x := (q.a.schedule l).clock.lower x
theorem val_bound (l : Active p L) (x : ℝ) : q.valAt l x ≤ (q.a.schedule l).length :=
  (q.a.schedule l).clock.upper x

theorem pitch_pos (b : Label p L) : 0 < q.pitch b :=
  div_pos (dy_pos q.r.scales.pos _) (by norm_num)

theorem between (e : Ends v p L) (l : Active p L) :
    q.initialLen e l + sizeAt u e / 2^89 < q.left (q.key e l) ∧
    q.right (q.key e l) < q.initialLen e l + sizeAt u e / 2^88 := by
  have pos : 0 < sizeAt u e / 2^91 := div_pos (size_bounds u e).1 (by norm_num)
  have n : 0 ≤ q.initialLen e l := q.val_nn _ _
  have lo := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg n pos.le))
  have hi := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one (q.initialLen e l / (sizeAt u e / 2^91)))
  unfold right left pitch
  rw [q.key_price]
  simp only [key,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith only [lo,hi,pos]

theorem fits (hb : b ∈ q.events s) :
    0 ≤ q.left b ∧ q.left b ≤ q.right b ∧ q.right b ≤ (q.a.schedule b.row).length := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (q.pitch_pos _).le,
    le_add_of_nonneg_right (q.pitch_pos _).le,?_⟩
  obtain ⟨e,_,_,_,he⟩ := q.event_mem hb
  have hi := (q.between e b.row).2
  rw [he] at hi
  have c := (q.finish_spec (q.center e) b.row).2.2
  rw [q.center_size] at c
  unfold initialLen at hi
  linarith only [hi,c,q.val_bound b.row (q.finish (q.center e) b.row)]

/-- A common time for all cells covering a given length on a fixed row.
The last point of the plateau is used even for the right endpoint. -/
theorem locate (l : Active p L) (x : ℝ) :
    ∃ t, 0 ≤ x → x ≤ (q.a.schedule l).length →
      t ≤ pre n ∧ q.valAt l t = x ∧ ∀ y, t < y → y ≤ pre n → x < q.valAt l y := by
  by_cases h : 0 ≤ x ∧ x ≤ (q.a.schedule l).length
  · have h0 : ShiftGeom.Steps.birth 0 ≤ pre n := ClockPath.birth_end ⟨0,ClockPath.has_time l⟩
    have last : (q.a.schedule l).value (pre n) = (q.a.schedule l).length :=
      ClockPath.end_value (q.a.schedule l)
    obtain ⟨y,_,hy,hv,top⟩ := q.a.latest l h0 h.1 (by
      rw [ClockPath.origin,zero_add,last]; exact h.2)
    simp only [ClockPath.origin,sub_zero] at hv top
    exact ⟨y,fun _ _ => ⟨hy,hv,top⟩⟩
  · exact ⟨0,fun a b => (h ⟨a,b⟩).elim⟩

def atLen (l : Active p L) (x : ℝ) := (q.locate l x).choose
def stamp (b : Label p L) := q.atLen b.row (q.right b)
def terminalPrice (b : Label p L) := q.a.label b.row (q.stamp b)

theorem inside_key (he : q.Light e) (hl : l ∈ q.doneRows e)
    (fit : q.left (q.key e l) < q.valAt l x ∧ q.valAt l x ≤ q.right (q.key e l)) :
    q.Inside e l x := by
  obtain ⟨a,b⟩ := q.between e l
  unfold initialLen at a b
  exact ⟨he,hl,by linarith only [a,fit.1],by linarith only [b,fit.2]⟩

theorem stamp_spec (hb : b ∈ q.events s) :
    q.stamp b ≤ pre n ∧ q.valAt b.row (q.stamp b) = q.right b ∧
      ∀ y, q.stamp b < y → y ≤ pre n → q.right b < q.valAt b.row y :=
  (q.locate _ _).choose_spec ((q.fits hb).1.trans (q.fits hb).2.1) (q.fits hb).2.2

theorem for_event (hb : b ∈ q.events s) (row : b.row = l)
    (fit : q.left b < y ∧ y ≤ q.right b) :
    ∃ e, q.Inside e l (q.atLen l y) ∧ b.n = q.r.idx e.1 := by
  subst l
  obtain ⟨e,_,he,hl,hk⟩ := q.event_mem hb
  have h := q.fits hb
  have eq : q.valAt b.row (q.atLen b.row y) = y :=
    ((q.locate b.row y).choose_spec (h.1.trans fit.1.le) (fit.2.trans h.2.2)).2.1
  refine ⟨e,q.inside_key he hl ?_,(congrArg Event.n hk).symm⟩
  rw [hk,eq]
  exact fit

theorem unique_bin (hb : b ∈ q.events s) (hf : f ∈ q.events s) (row : b.row = f.row)
    (scale : b.n = f.n) (bins : b.cell = f.cell) : b = f := by
  obtain ⟨_,_,_,_,xb⟩ := q.event_mem hb
  obtain ⟨_,_,_,_,xf⟩ := q.event_mem hf
  have ef : q.i = f.early := congrArg Event.early xf
  have eb : q.i = b.early := congrArg Event.early xb
  have same : b.early = f.early := eb.symm.trans ef
  cases b; cases f; simp_all only

theorem one_cell (hb : b ∈ q.events s) (hf : f ∈ q.events s)
    (row : b.row = f.row) (scale : b.n = f.n)
    (fb : q.left b < y ∧ y ≤ q.right b) (ff : q.left f < y ∧ y ≤ q.right f) : b = f := by
  have eq : q.pitch b = q.pitch f := by unfold pitch price; rw [scale]
  have ord (c d : Label p L) (pe : q.pitch c = q.pitch d) (lt : c.cell < d.cell) :
      q.right c ≤ q.left d := by
    have a : (c.cell:ℝ) + 1 ≤ d.cell := by exact_mod_cast lt
    unfold right left
    rw [pe]
    linarith only [mul_le_mul_of_nonneg_right a (q.pitch_pos d).le]
  apply q.unique_bin hb hf row scale
  exact le_antisymm (le_of_not_gt fun lt => fb.1.not_ge (ff.2.trans (ord f b eq.symm lt)))
    (le_of_not_gt fun lt => ff.1.not_ge (fb.2.trans (ord b f eq lt)))

#print axioms between
#print axioms for_event
#print axioms one_cell
end Stage
end SameCharge
