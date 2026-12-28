import RadiusGeom
import GridGeom
/-! Independent import test and bridge to every chronological prefix of GridGeom.
This file is downstream of both modules, so it cannot be imported by either. -/
namespace RadiusGeom.Bridge
open GridGeom
variable {ι : Type} [Fintype ι] {n : ℕ} {M B b : ℝ}

theorem indexed {α : Type} (H : List α) (ne : H ≠ []) :
    ∃ j : ℕ, ∃ f : ℕ → α, ((List.range (j+1)).map f).reverse = H := by
  have pos := List.length_pos_of_ne_nil ne
  let f (i : ℕ) := H.reverse.getD i (H.head ne)
  refine ⟨H.length - 1, f, ?_⟩
  rw [Nat.sub_add_cancel pos, ← List.reverse_inj, List.reverse_reverse]
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range]
  unfold f
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- The visits and the chosen late round do not affect the computed tests. -/
theorem gridOfPrices [Nonempty ι] (P : Prices n ι) (hp : ∀ t i, MetricGeom.mass (P t i) ≤ M)
    (hM : 0 < M) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ j : ℕ, ∃ f : ℕ → Test n ι,
      (∃ L, Run B (delta P) (projected (liftPrices P hp)) 1 0 L
        ((List.range (j+1)).map f).reverse) ∧
      ∀ a ≤ j, ∀ visits : List (Visit n ι),
        (Table.mk f a (projected (liftPrices P hp)) (delta P) b B visits).Executed := by
  have m := rawMotion P hp hM hB
  have ht : 2 ≤ Fintype.card ι + 1 := Nat.succ_le_succ Fintype.card_pos
  obtain ⟨S,X,first⟩ := Run.start.advance m ht
  obtain ⟨R,L,tail,run⟩ := first.finish m
  rw [terminal_zero _ (run.state m).inv] at run
  obtain ⟨j,f,he⟩ := indexed _ (show tail ++ [⟨Fintype.card ι + 1,
    fun _ _ => 4 * B, X⟩] ≠ ([] : List (Test n ι)) by simp)
  rw [← he] at run
  refine ⟨j,f,⟨L,run⟩,?_⟩
  intro a ha visits
  let p := Table.mk f a (projected (liftPrices P hp)) (delta P) b B visits
  have full : p.Ran (j+1) := ⟨1,0,L,run⟩
  exact ⟨hb,m,Table.prefix_run (p := p) m full (a+1) (Nat.succ_le_succ ha)⟩

#print axioms gridOfPrices
#print axioms Table.Executed.allLabels
#check RadiusGeom.solve
#check RadiusGeom.solveStep
#check RadiusGeom.constructPrices
#check RadiusGeom.Run.peel
end RadiusGeom.Bridge
