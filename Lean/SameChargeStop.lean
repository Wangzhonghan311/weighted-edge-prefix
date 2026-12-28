import GridGeom

/-! §7. Stopping at a simultaneous completion is harmless: the counts
on the other side are evaluated strictly before the stopping time. -/
noncomputable section
namespace SameCharge
open scoped Classical
open Finset
variable {H τ : Type} {U : ℕ}

theorem rows_of_enough {P : H → τ → Prop} [Nonempty τ]
    (h : Check.Enough U P) :
    ∃ s : Finset H, ∃ f : H → τ, s.card = U ∧ ∀ i ∈ s, P i (f i) := by
  obtain ⟨r,inj,w⟩ := h
  let s := univ.image r
  have yes : ∀ i : H, ∃ t, i ∈ s → P i t := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      obtain ⟨t,ht⟩ := w k
      exact ⟨t,fun _ => ht⟩
    · exact ⟨Classical.arbitrary _,fun a => (hi a).elim⟩
  choose f hf using yes
  exact ⟨s,f,by rw [show s = _ from rfl, card_image_of_injective _ (fun {_ _} => inj _ _),
    card_univ,Fintype.card_fin],fun i hi => hf i hi⟩

theorem trim (s : Bool → Finset H) (d : Finset H)
    (size : ∀ a, (s a).card = U) (few : 2*d.card < U)
    (both : ∀ i ∈ s true, i ∈ s false → i ∈ d) :
    ∃ r : Bool → Finset H, (∀ a, (r a).card = (U+1)/2) ∧
      (∀ a, r a ⊆ s a \ d) ∧ Disjoint (r true) (r false) := by
  have ex (a : Bool) : ∃ t ⊆ s a \ d, t.card = (U+1)/2 := by
    apply exists_subset_card_eq
    have := le_card_sdiff d (s a)
    rw [size] at this
    omega
  choose r sub card using ex
  refine ⟨r,card,sub,disjoint_left.mpr ?_⟩
  intro i hi hj
  obtain ⟨ht,hd⟩ := mem_sdiff.mp (sub true hi)
  exact hd (both i ht (mem_sdiff.mp (sub false hj)).1)

variable [LinearOrder τ]
def doneAt (s : Finset H) (endAt : H → τ) (u : τ) :=
  s.filter fun i => endAt i ≤ u
def waiting (s : Finset H) (endAt : H → τ) (u : τ) :=
  s.filter fun i => u < endAt i

theorem first_half (s : Finset H) (endAt : H → τ) (hs : 0 < s.card) :
    ∃ t, (∃ i ∈ s, endAt i = t) ∧ s.card ≤ 2*(doneAt s endAt t).card ∧
      ∀ u < t, 2*(doneAt s endAt u).card < s.card := by
  let q := s.filter fun i => s.card ≤ 2*(doneAt s endAt (endAt i)).card
  obtain ⟨i,hi,mx⟩ := exists_max_image s endAt (card_pos.mp hs)
  have full : doneAt s endAt (endAt i) = s := filter_true_of_mem mx
  have hiq : i ∈ q := mem_filter.mpr ⟨hi,by rw [full]; omega⟩
  obtain ⟨k,hk,mn⟩ := exists_min_image q endAt ⟨i,hiq⟩
  obtain ⟨hks,good⟩ := mem_filter.mp hk
  refine ⟨endAt k,⟨k,hks,rfl⟩,good,?_⟩
  intro u hu
  by_contra! bad
  obtain ⟨j,hj,top⟩ := exists_max_image (doneAt s endAt u) endAt
    (card_pos.mp (by omega))
  have sub : doneAt s endAt u ⊆ doneAt s endAt (endAt j) :=
    fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,top x hx⟩
  have js := mem_filter.mp hj
  exact (hu.not_ge ((mn j (mem_filter.mpr ⟨js.1,bad.trans
    (Nat.mul_le_mul_left 2 (card_le_card sub))⟩)).trans js.2))

structure Stopped (s : Bool → Finset H) (endAt : Bool → H → τ)
    (U : ℕ) (winner : Bool) (t : τ) : Prop where
  event : ∃ i ∈ s winner, endAt winner i = t
  enough : U ≤ 4*(doneAt (s winner) (endAt winner) t).card
  first : ∀ a, ∀ u < t, 2*(doneAt (s a) (endAt a) u).card < (s a).card
  pending : ∀ u < t, U ≤ 4*(waiting (s (!winner)) (endAt (!winner)) u).card

theorem stop (s : Bool → Finset H) (endAt : Bool → H → τ) (hU : 0 < U)
    (size : ∀ a, (s a).card = (U+1)/2) :
    ∃ a t, Stopped s endAt U a t := by
  choose t event enough first using fun a => first_half (s a) (endAt a)
    (by rw [size]; omega)
  obtain ⟨a,_,mn⟩ := exists_min_image univ t univ_nonempty
  have prior (b) (u) (hu : u < t a) := first b u (hu.trans_le (mn b (mem_univ _)))
  refine ⟨a,t a,event a,?_,prior,?_⟩
  · have := enough a
    rw [size] at this
    omega
  · intro u hu
    have bd := prior (!a) u hu
    have partition : (doneAt (s (!a)) (endAt (!a)) u).card +
        (waiting (s (!a)) (endAt (!a)) u).card = (s (!a)).card := by
      simpa only [doneAt,waiting,not_le] using
        card_filter_add_card_filter_not (s := s (!a)) (fun i => endAt (!a) i ≤ u)
    have := size (!a)
    omega

#print axioms rows_of_enough
#print axioms trim
#print axioms stop
end SameCharge
