import RoundSampleClaim
import HitSliceMetric

/-! Converting the finite hit assignments to actual unsplit HitSlice
batches. The dummy value outside the mark list is itself a used label.
All identities restricted to the mark list are independent of this value. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 1600000

variable {M E : Type}

namespace Family.Selection
variable {a : Family M E} (k : Selection a)

def totalUse (x : M) : E :=
  if h : x ∈ k.marks then k.use x h else
    k.use (k.marks.head k.nonempty) (List.head_mem k.nonempty)

theorem use_eq {x : M} (h : x ∈ k.marks) : k.totalUse x = k.use x h := by
  rw [totalUse,dite_eq_left h]

theorem enters {x : M} (h : x ∈ k.marks) :
    k.totalUse x ∈ k.labels ∧ a.link x (k.totalUse x) := by
  rw [k.use_eq h]
  exact k.valid x h

theorem users {e : E} :
    e ∈ k.labels ↔ ∃ x ∈ k.marks, k.totalUse x = e := by
  constructor
  · intro he
    obtain ⟨x,hx,eq⟩ := k.exactImage _ he
    exact ⟨x,hx,(k.use_eq hx).trans eq⟩
  · rintro ⟨x,hx,rfl⟩
    exact (k.enters hx).1

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {s : Finset (Ends v p L)} {pick : Ends v p L → Ends v p L}
  {b : Family (Ends v p L) E}
variable (t : Selection b) (q : SameCharge.Stage u) (owner : E → Active p L)
  (price : E → MetricGeom.Ball n L)

def batch : HitSlice.Batch u q.a E where
  H := q.h
  marks := t.marks
  labels := t.labels
  uses := t.totalUse
  be := b.price
  owner := owner
  price := price

theorem batch_valid :
    ∀ x ∈ (t.batch q owner price).marks,
      (t.batch q owner price).uses x ∈ (t.batch q owner price).labels :=
  fun _ hx => (t.enters hx).1

theorem batch_used :
    ∀ e ∈ (t.batch q owner price).labels, ∃ x ∈ (t.batch q owner price).marks,
      (t.batch q owner price).uses x = e :=
  fun _ he => t.users.mp he

theorem batch_scale (h : ∀ x ∈ b.marks, ∀ e, b.link x e → b.price e = sizeAt u x) :
    ∀ x ∈ (t.batch q owner price).marks,
      (t.batch q owner price).be ((t.batch q owner price).uses x) = sizeAt u x :=
  fun x hx => h x (t.fromMarks.subset hx) _ (t.enters hx).2

theorem batch_fit (fit : ∀ x ∈ b.marks, ∀ e, b.link x e →
    MetricGeom.N (timeAt x) (ballAt u x) (price e) ≤ 66*sizeAt u x) :
    (t.batch q owner price).Fit :=
  fun x hx => fit x (t.fromMarks.subset hx) _ (t.enters hx).2

theorem batch_sep (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (sub : ∀ x ∈ b.marks, x ∈ s) :
    (t.batch q owner price).Separated :=
  (t.batch q owner price).separated sel (fun x hx => sub x (t.fromMarks.subset hx))

#print axioms users
#print axioms batch_used
#print axioms batch_scale
#print axioms batch_fit
end Family.Selection

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {s : Finset (Ends v p L)} {pick : Ends v p L → Ends v p L}
  {r : VisitSplit.Plan u} {i j : ℕ} {q : SameCharge.Stage u}
  {x : Ends v p L} {k : Keys u E}

/-- These facts are independent of which retained label a mark uses. -/
def Early (r : VisitSplit.Plan u) (s : Finset (Ends v p L)) (i : ℕ) (x : Ends v p L) :=
  x ∈ s ∧ ¬r.Medium x ∧ r.first x = i

theorem off_early (hx : x ∈ (off r s i j).marks) : Early r s i x := by
  have h : x ∈ r.mixSet s i j := Finset.mem_toList.mp hx
  obtain ⟨m,hx,e,_⟩ := Finset.mem_filter.mp h
  exact ⟨m,hx.1,e⟩

theorem light_early (hx : x ∈ (cells q s k).family.marks) : Early q.r s q.i x := by
  have h : x ∈ light q s := Finset.mem_toList.mp hx
  obtain ⟨m,hx⟩ := Finset.mem_filter.mp h
  exact ⟨m,hx.1.1.1,hx.1.2⟩

theorem off_scale (x : Ends v p L) (_ : x ∈ (off r s i j).marks)
    (e : Event (Active p L)) (h : (off r s i j).link x e) :
    (off r s i j).price e = sizeAt u x := h.2.2.1

theorem light_scale (h : GridOK q s k) (x : Ends v p L) (hx : x ∈ (cells q s k).family.marks)
    (e : E) (hxe : (cells q s k).family.link x e) :
    (cells q s k).family.price e = sizeAt u x := by
  obtain ⟨l,hl,rfl⟩ := hxe
  exact h.scale x (Finset.mem_toList.mp hx) l hl

#print axioms off_early
#print axioms light_early
#print axioms light_scale
end RoundSample
end
