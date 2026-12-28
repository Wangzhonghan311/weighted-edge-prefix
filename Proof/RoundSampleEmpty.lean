module

public import Proof.RoundSampleDraw

@[expose] public section

/-! No transfer theorem is needed when the retained labels hit no mark.
There are then no used labels, losses, classes, or lengths to charge. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds
open scoped Classical
set_option maxHeartbeats 1500000

variable {M E C : Type}

def emptyPlan : Transfer.Plan ℝ Empty Empty Empty :=
  ⟨[],Empty.elim,Empty.elim,Empty.elim,Empty.elim,Empty.elim,Empty.elim,Empty.elim,
    Empty.elim,Empty.elim,Empty.elim,Empty.elim,Empty.elim,Empty.elim⟩

def emptySlice : Height.Slice ℝ :=
  ⟨Empty, Empty, Empty, Empty, Empty, emptyPlan, [], Empty.elim, Empty.elim,
    Empty.elim, Empty.elim, [], Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

def emptyStart : Height.Initial ℝ :=
  ⟨Empty, Empty, [], [], Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

def emptyLinks : emptyStart.Links (fun _ : C => emptySlice) :=
  ⟨fun _ => Empty.elim, fun _ => Empty.elim, fun _ => Empty.elim, Empty.elim⟩

def emptyPieces (C : Type) (U : ℝ) : Pieces C ℝ :=
  ⟨[], fun _ => emptySlice, U, 1 / 2^78, 0, 0, 0, 10000000 * 2^78, 0⟩

theorem empty_ok {U g W a : ℝ} (hu : 1 ≤ U) (hg : 1 ≤ g) (hw : 0 ≤ W) (ha : 0 ≤ a) :
    Slices (emptyPieces C U) 0 0 g (1/U) W a := by
  have up : 0 < U := zero_lt_one.trans_le hu
  refine ⟨⟨hu,?_,hg,le_rfl,le_rfl,le_rfl,?_,?_⟩,?_,⟨by positivity,le_rfl,le_rfl,le_rfl⟩,
    ?_,?_,?_,emptyStart,emptyLinks,rfl,rfl,?_⟩
  · norm_num [emptyPieces]
  · norm_num [emptyPieces]
  · norm_num [emptyPieces]
  · exact div_mul_cancel₀ _ up.ne'
  · change (0:ℝ) ≤ _
    positivity
  · simp [emptyPieces]
  · change (0:ℝ) ≤ _
    linarith only [hg]
  · constructor <;> simp [emptyStart,emptyPieces]

namespace Family
variable (a : Family M E)

theorem unused {l : List E} (h : a.hits l = []) : a.used l = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨x,hx,_⟩ := a.mem_used.mp he
  rw [h] at hx
  exact List.not_mem_nil hx

theorem empty_transfer {l : List E} {U g W active : ℝ}
    (hu : 1 ≤ U) (hg : 1 ≤ g) (hw : 0 ≤ W) (ha : 0 ≤ active)
    (h : a.hits l = []) :
    Slices (emptyPieces C U) (tot (a.hits l) a.weight) (tot (a.used l) a.price)
      g (1/U) W active := by
  rw [a.unused h,h,Cross.nil,Cross.nil]
  exact empty_ok hu hg hw ha

/-- Each assignment uses only marks and labels of the source family.
The lists inherit their original order and have no duplicate labels.
Users are represented by membership proofs even if M is empty. -/
structure Selection (a : Family M E) where
  marks : List M
  labels : List E
  use : ∀ x, x ∈ marks → E
  nonempty : marks ≠ []
  fromMarks : marks.Sublist a.marks
  fromLabels : labels.Sublist a.labels
  marksOnce : marks.Nodup
  labelsOnce : labels.Nodup
  valid : ∀ x, ∀ hx : x ∈ marks, use x hx ∈ labels ∧ a.link x (use x hx)
  exactImage : ∀ e ∈ labels, ∃ x, ∃ hx : x ∈ marks, use x hx = e

def selection (l : List E) (hl : l.Sublist a.labels) (h : a.hits l ≠ [])
    (hm : a.marks.Nodup) (he : a.labels.Nodup) : Selection a where
  marks := a.hits l
  labels := a.used l
  use := a.pick l
  nonempty := h
  fromMarks := List.filter_sublist
  fromLabels := List.filter_sublist.trans hl
  marksOnce := hm.sublist List.filter_sublist
  labelsOnce := he.sublist (List.filter_sublist.trans hl)
  valid := a.assigned l
  exactImage _ h' := a.mem_used.mp h'

/-- A purely geometric interface, free of draws, probabilities and
expectations. Empty outcomes are discharged internally. -/
def Geometric (C : Type) (g inv W : ℝ) : Prop :=
  ∀ k : Selection a, ∃ p : Pieces C ℝ,
    Slices p (tot k.marks a.weight) (tot k.labels a.price) g inv W 1

theorem pieces {U g W active : ℝ} (hu : 1 ≤ U) (hg : 1 ≤ g) (hw : 0 ≤ W) (ha : 0 ≤ active)
    (hm : a.marks.Nodup) (he : a.labels.Nodup)
    (on : a.marks ≠ [] → active = 1)
    (tr : a.marks ≠ [] → a.Geometric C g (1/U) W) :
    ∃ f : List E → Pieces C ℝ, ∀ l : List E, l.Sublist a.labels →
      Slices (f l) (tot (a.hits l) a.weight) (tot (a.used l) a.price) g (1/U) W active := by
  refine Classical.axiomOfChoice (r := fun (l : List E) (p : Pieces C ℝ) => l.Sublist a.labels →
    Slices p (tot (a.hits l) a.weight) (tot (a.used l) a.price) g (1/U) W active) ?_
  intro l
  by_cases hl : l.Sublist a.labels
  · by_cases h : a.hits l = []
    · exact ⟨emptyPieces C U,fun _ => a.empty_transfer hu hg hw ha h⟩
    · have nonempty : a.marks ≠ [] := fun eq => h (by simp [hits,eq])
      obtain ⟨p,hp⟩ := tr nonempty (a.selection l hl h hm he)
      refine ⟨p,fun _ => ?_⟩
      rw [on nonempty]
      exact hp
  · exact ⟨emptyPieces C U,fun h => (hl h).elim⟩

end Family
end RoundSample
end
