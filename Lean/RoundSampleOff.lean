import RoundSampleDraw
import VisitSplitGrid

/-! Draws on actual endpoints, using one common late-round table, including
the empty and ineligible pairs. A geometric transfer remains per sublist. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 1800000

theorem tot_toList {A : Type} (F : Finset A) (f : A → ℝ) :
    tot F.toList f = ∑ a ∈ F, f a := by
  have eq : ∀ l : List A, tot l f = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [Cross.cons,List.map_cons,List.sum_cons,ih]
  rw [eq,← List.sum_toFinset f (Finset.nodup_toList _)]
  simp

theorem Upos {n : ℕ} {H : Type} [Fintype H] {q : Table n H} (h : q.History) :
    0 < q.U := by
  have ht := h.rank_all q.late
  unfold Table.U
  omega

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}
variable (r : VisitSplit.Plan u) (s : Finset (Ends v p L)) (i j : ℕ)

def relation (x : Ends v p L) (e : Event (Active p L)) : Prop :=
  let q := r.tables s j
  e ∈ AltGrid.pair q i ∧ e.n = r.idx x.1 ∧ q.data.B e.n = sizeAt u x ∧
    ∃ t, let w := (r.mark x).visit e.row t
         w ∈ q.visits ∧ q.Chosen w ∧ AltGrid.Linked q w e

def off : Family (Ends v p L) (Event (Active p L)) where
  marks := (r.mixSet s i j).toList
  labels := AltGrid.pair (r.tables s j) i
  link := relation r s i j
  weight := sizeAt u
  price e := (r.tables s j).data.B e.n
  U := (r.tables s j).U

theorem enough : (off r s i j).Enough 1 := by
  apply Family.enough_of_inj
  intro x hx
  have hx' : x ∈ r.mixSet s i j := Finset.mem_toList.mp hx
  obtain ⟨g,inj,all⟩ := r.labels s hx'
  refine ⟨_,(Nat.one_mul _).symm.le,g,?_,fun k => ⟨(all k).1,all k⟩⟩
  intro k l h
  exact inj (congrArg Event.row h)

theorem off_mass :
    tot (off r s i j).marks (off r s i j).weight = Zmarks u (r.mixSet s i j) :=
  tot_toList _ _

theorem off_hit (hj : j ≤ r.last) :
    Zmarks u (r.mixSet s i j) ≤ 2 * avg (off r s i j).draw (off r s i j).draw.z := by
  rw [← off_mass]
  exact Family.full _ (Upos (r.history s hj))
    (fun x _ => (size_bounds u x).1.le) (enough r s i j)

theorem off_used (hj : j ≤ r.last) :
    avg (off r s i j).draw (off r s i j).draw.y ≤
      (1 / ((r.tables s j).U:ℝ)) * AltGrid.Y (r.tables s j) i :=
  Family.cost _ (Upos (r.history s hj)) (fun e _ => (dy_pos (r.history s hj).base e.n).le)

def caught := avg (off r s i j).draw (off r s i j).draw.z

/-- Only the data a transfer needs: a sublist of the actual pair,
and the exact lists of hits and of labels used on this sublist. -/
def TransferOn {C : Type} (pieces : List (Event (Active p L)) → Pieces C ℝ)
    (g inv W slots : ℝ) : Prop :=
  ∀ l : List (Event (Active p L)), l.Sublist (AltGrid.pair (r.tables s j) i) →
    Slices (pieces l) (tot ((off r s i j).hits l) (sizeAt u))
      (tot ((off r s i j).used l) (fun e => (r.tables s j).data.B e.n)) g inv W slots

/-- Directly matches the mixed field of Payment. No hit or expectation
assumptions. The caught field is computed, never chosen by the caller. -/
theorem offOK {E A C : Type} (b : Book ℕ E A ℝ) (W : ℝ)
    (pieces : List (Event (Active p L)) → Pieces C ℝ)
    (hj : j ≤ r.last)
    (z : b.marks i j = Zmarks u (r.mixSet s i j))
    (inv : b.invU j = 1/((r.tables s j).U:ℝ))
    (tr : TransferOn r s i j pieces (b.g i) (b.invU i) W (b.slots i j)) :
    OffOK (AltGrid.priced {b with caught := caught r s} (r.tables s)) i j W
      (off r s i j).draw (fun t => pieces t.1) := by
  have hu : 0 < (off r s i j).U := Upos (r.history s hj)
  refine ⟨Family.probability _ hu,Family.total _,rfl,?_,?_,?_⟩
  · change b.marks i j ≤ _
    rw [z]
    exact off_hit r s i j hj
  · change _ ≤ b.invU j * AltGrid.Y (r.tables s j) i
    rw [inv]
    exact off_used r s i j hj
  · intro t ht
    exact tr t.1 (sub ht)

/-- A selected label really belongs to the merged pair, has a user,
and carries a linked original visit at the correct scale. -/
theorem off_selected {l : List (Event (Active p L))} {e : Event (Active p L)}
    (he : e ∈ (off r s i j).used l) :
    ∃ x ∈ r.mixSet s i j, ∃ hx : x ∈ (off r s i j).hits l,
      (off r s i j).pick l x hx = e ∧ relation r s i j x e := by
  obtain ⟨x,hx,rfl⟩ := (off r s i j).mem_used.mp he
  exact ⟨x,Finset.mem_toList.mp (((off r s i j).mem_hits.mp hx).1),hx,rfl,
    ((off r s i j).assigned l x hx).2⟩

#print axioms enough
#print axioms off_hit
#print axioms off_used
#print axioms offOK
#print axioms off_selected
end RoundSample
end

