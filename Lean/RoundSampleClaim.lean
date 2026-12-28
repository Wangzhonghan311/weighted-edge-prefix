import RoundSampleStage

/-! A sufficient condition for the original RoundClaim. There is no
probability, book, profile of costs, covering, loop order or artificial
payment object in the hypotheses. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds VisitSplit EdgePrefix EdgePrefix.RealTree RunInput
open scoped Classical
set_option maxHeartbeats 2000000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} {pick : Ends v p L → Ends v p L}
variable {E C : Type} (r : VisitSplit.Plan u) (s : Finset (Ends v p L))

def SameGeometry (E C : Type) : Prop :=
  ∀ i, ∀ hi : i ≤ r.last, let q : SameCharge.Stage u := ⟨r,i,hi⟩
    ∃ k : Keys u E, GridOK q s k ∧ LightGeometry q s k C

theorem same_at (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (h : SameGeometry r s E C) (i : ℕ) (hi : i ≤ r.last) :
    ∃ a : Diag n L E C, DiagOK a ((book r s).invU i)
      (RealTree.budget p L r.B) ((book r s).g i) ∧ r.diagonal s i = a.heavy + a.light := by
  let q : SameCharge.Stage u := ⟨r,i,hi⟩
  obtain ⟨k,hk,tr⟩ := h i hi
  have eg : (book r s).g i = (G q.T:ℝ) := congrArg Nat.cast (rank_eq r s i)
  have eu : (r.tables s i).U = q.U := by
    change (r.tests (min i i)).T / 2 = _
    rw [min_self]
    rfl
  have ei : (book r s).invU i = 1/(q.U:ℝ) := by
    change 1/((r.tables s i).U:ℝ) = _
    rw [eu]
  rw [eg,ei]
  exact stage q s sel k hk tr

theorem same_all (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (h : SameGeometry r s E C) :
    ∃ a : ℕ → Diag n L E C, SameOK r s a := by
  let get := same_at r s sel h
  let a : ℕ → Diag n L E C :=
    fun i => if hi : i ≤ r.last then (get i hi).choose else (get 0 (Nat.zero_le _)).choose
  refine ⟨a,?_⟩
  intro i hi
  have hh := r.mem_ids.mp hi
  have eq : a i = (get i hh).choose := dite_eq_left hh
  rw [eq]
  exact ⟨(get i hh).choose_spec.1,(get i hh).choose_spec.2.le⟩

theorem provide (sel : Marks.Selection timeAt (sizeAt u) (ballAt u) s pick)
    (offTr : MixedGeometry r s C) (sameTr : SameGeometry r s E C) :
    ∃ q : Payment n (Active p L) (RealTree.budget p L r.B) (Zmarks u s),
      ∀ i ∈ q.ids, ∃ k ≤ r.last, ∃ vs,
        q.tables i = table (bounded u) r.B r.b r.tests k vs := by
  obtain ⟨a,ok⟩ := same_all r s sel sameTr
  exact ⟨payment r s sel offTr a ok,realized r s sel offTr a ok⟩

/-- Same and mixed transfers may use different label types. C indexes
the residue classes, common to the two instances of the transfer lemma. -/
def Geometry : Prop :=
  ∀ {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
    (u : UnitGroup v p L) (s : Finset (Ends v p L)) (f : Ends v p L → Ends v p L),
    Marks.Selection timeAt (sizeAt u) (ballAt u) s f →
    ∀ r : VisitSplit.Plan u, ∃ E C : Type, MixedGeometry r s C ∧ SameGeometry r s E C

theorem roundClaim (h : Geometry) : RoundClaim := by
  intro m n v p L u s f sel B b idx sc j tests run
  let r : VisitSplit.Plan u := ⟨B,b,idx,j,tests,sc,run⟩
  obtain ⟨E,C,offTr,sameTr⟩ := h u s f sel r
  exact provide r s sel offTr sameTr

#print axioms same_all
#print axioms provide
#print axioms roundClaim
end RoundSample
end

