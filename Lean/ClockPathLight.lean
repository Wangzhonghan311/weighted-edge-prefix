import SameChargeCells

/-! Light same-round labels, proof.tex 1080-1106. We keep the very
same cell and rightmost plateau representative selected by SameCharge.
All bounds below apply to every incidence, not just a chosen user. -/
noncomputable section
namespace SameCharge.Stage
open EdgePrefix EdgePrefix.RealTree RunInput MetricGeom
open scoped Classical
set_option maxHeartbeats 1000000
variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L} (q : Stage u)
  {e : Ends v p L} {l : Active p L} {b : Label p L}
  {s : Finset (Ends v p L)}

theorem key_active (he : q.Light e) (hl : l ∈ q.doneRows e) :
    q.ActiveAt e l (q.stamp (q.key e l)) := by
  have mem : q.key e l ∈ q.events {e} :=
    (RoundSample.cells q {e} q.keys).candidate.mpr
      ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,he⟩,l,hl,rfl⟩
  have eq : q.valAt l (q.stamp (q.key e l)) = q.right (q.key e l) :=
    (q.stamp_spec mem).2.1
  apply q.active
  apply q.inside_key he hl
  rw [eq]
  exact ⟨lt_add_of_pos_right _ (q.pitch_pos _),le_rfl⟩

/-- Earlier projections see precisely the stamped physical price,
including when the selected instant is on a zero-motion plateau. -/
theorem stamp_projection {t : ℕ} (ht : t ≤ (q.a.schedule b.row).depth (q.stamp b)) :
    observe t (q.terminalPrice b) = observe t (q.z b.row (q.stamp b)) :=
  q.a.label_at b.row ht

theorem key_close (he : q.Light e) (hl : l ∈ q.doneRows e) :
    N (timeAt e) (ballAt u e) (q.terminalPrice (q.key e l)) ≤ 65 * sizeAt u e := by
  have h := q.key_active he hl
  have deep : timeAt e ≤ (q.a.schedule (q.key e l).row).depth (q.stamp (q.key e l)) :=
    (q.a.schedule l).deep (i := e.1.val.val) h.begin_at h.end_at
  unfold N
  rw [q.stamp_projection deep]
  apply (gap_tri _ (observe (timeAt e) (ballAt u (q.center e))) _).trans
  change N (timeAt e) (ballAt u e) (ballAt u (q.center e)) +
    N (timeAt e) (ballAt u (q.center e)) (q.z l (q.stamp (q.key e l))) ≤ _
  linarith only [q.center_gap e,h.close,(size_bounds u e).1]

/-- The complete incidence relation of the sampler, before any
retention, gives the correct physical owner and exact scale. -/
theorem link_info (me : e ∈ RoundSample.light q s)
    (link : (RoundSample.cells q s q.keys).family.link e b) :
    b ∈ q.events s ∧ b.row ∈ q.doneRows e ∧ q.key e b.row = b ∧
      q.price b = sizeAt u e ∧ q.ActiveAt e b.row (q.stamp b) ∧
      N (timeAt e) (ballAt u e) (q.terminalPrice b) ≤ 65 * sizeAt u e := by
  obtain ⟨l,hl,key⟩ := link
  change q.key e l = b at key
  subst b
  have he := (Finset.mem_filter.mp me).2
  exact ⟨(RoundSample.cells q s q.keys).candidate.mpr ⟨e,me,l,hl,rfl⟩,hl,rfl,
    q.key_price e l,q.key_active he hl,q.key_close he hl⟩

theorem link_fit (me : e ∈ RoundSample.light q s)
    (link : (RoundSample.cells q s q.keys).family.link e b) :
    N (timeAt e) (ballAt u e) (q.terminalPrice b) ≤ 66 * sizeAt u e := by
  have h := (q.link_info me link).2.2.2.2.2
  linarith only [h,(size_bounds u e).1]

theorem link_delay (me : e ∈ RoundSample.light q s)
    (link : (RoundSample.cells q s q.keys).family.link e b) :
    ClockPath.start e ≤ q.stamp b ∧ q.stamp b ≤ ShiftGeom.Steps.pre n ∧
    q.lag e b.row (q.stamp b) ≤ q.d * q.price b ∧
    q.a.delay e b.row (q.stamp b) ≤ q.h * q.price b := by
  obtain ⟨_,_,_,scale,ac,_⟩ := q.link_info me link
  rw [scale]
  exact ⟨ac.begin_at,ac.end_at,ac.upper,
    ac.upper.trans (mul_le_mul_of_nonneg_right q.dh (size_bounds u e).1.le)⟩

#print axioms key_active
#print axioms key_close
#print axioms link_info
#print axioms link_fit
#print axioms link_delay
end SameCharge.Stage
end
