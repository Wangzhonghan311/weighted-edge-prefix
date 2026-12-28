import RoundSample

/-! Assign one retained label per hit mark. The cost passed to the
transfer theorem counts exactly the image of this assignment. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds
open scoped Classical
set_option maxHeartbeats 1400000

variable {E M : Type}

structure Family (M E : Type) where
  marks : List M
  labels : List E
  link : M → E → Prop
  weight : M → ℝ
  price : E → ℝ
  U : ℕ

namespace Family
variable (a : Family M E)

def hits (l : List E) := a.marks.filter (fun m => decide (Hit (a.link m) l))

theorem mem_hits {l : List E} {m : M} :
    m ∈ a.hits l ↔ m ∈ a.marks ∧ Hit (a.link m) l := by simp [hits]

/-- Choice is made once per hit mark and outcome. -/
def pick (l : List E) (m : M) (hm : m ∈ a.hits l) : E :=
  Classical.choose ((a.mem_hits.mp hm).2)

theorem pick_spec (l : List E) (m : M) (hm : m ∈ a.hits l) :
    a.pick l m hm ∈ l ∧ a.link m (a.pick l m hm) :=
  Classical.choose_spec ((a.mem_hits.mp hm).2)

def used (l : List E) := l.filter (fun e => decide (∃ m, ∃ hm : m ∈ a.hits l, a.pick l m hm = e))

theorem mem_used {l : List E} {e : E} :
    e ∈ a.used l ↔ ∃ m, ∃ hm : m ∈ a.hits l, a.pick l m hm = e := by
  simp only [used,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨by obtain ⟨m,hm,rfl⟩ := h; exact (a.pick_spec l m hm).1,h⟩⟩

theorem assigned (l : List E) (m : M) (hm : m ∈ a.hits l) :
    a.pick l m hm ∈ a.used l ∧ a.link m (a.pick l m hm) :=
  ⟨a.mem_used.mpr ⟨m,hm,rfl⟩,(a.pick_spec l m hm).2⟩

def draw : Draw (Outcome E) ℝ where
  samples := toss (1/(a.U:ℝ)) a.labels
  prob := Prod.snd
  z s := tot (a.hits s.1) a.weight
  y s := tot (a.used s.1) a.price

theorem sublabels {s : Outcome E} (hs : s ∈ a.draw.samples) :
    (a.used s.1).Sublist a.labels :=
  (List.filter_sublist).trans (sub hs)

theorem no_duplicates (nd : a.labels.Nodup) {s : Outcome E} (hs : s ∈ a.draw.samples) :
    (a.used s.1).Nodup := nd.sublist (a.sublabels hs)

theorem probability (hu : 0 < a.U) (s : Outcome E) (hs : s ∈ a.draw.samples) :
    0 ≤ a.draw.prob s := pos (rate hu).1 (rate hu).2 _ _ hs

theorem total : tot a.draw.samples a.draw.prob = 1 := unit_mass _ _

theorem cost (hu : 0 < a.U) (free : ∀ e ∈ a.labels, 0 ≤ a.price e) :
    avg a.draw a.draw.y ≤ (1/(a.U:ℝ)) * tot a.labels a.price := by
  rw [← retained]
  apply Cross.mono
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (a.probability hu s hs)
  change tot (a.used s.1) a.price ≤ tot s.1 a.price
  rw [used,AltGrid.total_filter]
  apply Cross.mono
  intro e he
  split
  · exact le_rfl
  · exact free _ ((sub hs).subset he)

/-- Linearity over marks (with multiplicity), on the very same finite
space for all marks, even when two events coincide. -/
theorem expected :
    avg a.draw a.draw.z =
      tot a.marks (fun m => a.weight m * mean (1/(a.U:ℝ)) a.labels
        (fun l => if Hit (a.link m) l then 1 else 0)) := by
  change tot (toss (1/(a.U:ℝ)) a.labels)
    (fun s => s.2 * tot (a.hits s.1) a.weight) = _
  simp only [hits,AltGrid.total_filter,decide_eq_true_eq,← Cross.times]
  rw [Cross.swap]
  congr 1
  funext m
  unfold mean
  rw [← Cross.times]
  congr 1
  funext s
  by_cases hit : Hit (a.link m) s.1 <;> simp [hit,mul_comm]

def Enough (q : ℕ) : Prop :=
  ∀ m ∈ a.marks, a.U ≤ q * count (a.link m) a.labels

theorem lower {q : ℕ} (hu : 0 < a.U) (nn : ∀ m ∈ a.marks, 0 ≤ a.weight m)
    (enough : a.Enough q) :
    tot a.marks a.weight ≤ ((q:ℝ)+1) * avg a.draw a.draw.z := by
  rw [a.expected,← Cross.times]
  apply Cross.mono
  intro m hm
  have h := mul_le_mul_of_nonneg_left (cover hu a.labels (a.link m) (enough m hm)) (nn m hm)
  rw [mul_one,mul_left_comm] at h
  exact h

theorem full (hu : 0 < a.U) (nn : ∀ m ∈ a.marks, 0 ≤ a.weight m)
    (enough : a.Enough 1) : tot a.marks a.weight ≤ 2 * avg a.draw a.draw.z := by
  simpa only [Nat.cast_one,one_add_one_eq_two] using a.lower hu nn enough

theorem quarter (hu : 0 < a.U) (nn : ∀ m ∈ a.marks, 0 ≤ a.weight m)
    (enough : a.Enough 4) : tot a.marks a.weight ≤ 5 * avg a.draw a.draw.z := by
  have h := a.lower hu nn enough
  norm_num at h
  exact h

theorem enough_of_inj {q : ℕ}
    (many : ∀ m ∈ a.marks, ∃ k, a.U ≤ q*k ∧ ∃ f : Fin k → E,
        Function.Injective f ∧ ∀ j, f j ∈ a.labels ∧ a.link m (f j)) :
    a.Enough q := by
  intro m hm
  obtain ⟨k,hk,f,inj,ok⟩ := many m hm
  exact hk.trans (Nat.mul_le_mul_left _ (count_le f inj ok))

#print axioms assigned
#print axioms cost
#print axioms expected
#print axioms full
#print axioms quarter
end Family
end RoundSample
end

