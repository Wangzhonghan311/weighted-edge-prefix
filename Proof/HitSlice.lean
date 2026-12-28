module

public import Proof.Detour
public import Proof.MetricGeom
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! Lemma 7. Use the last lower contact before the first upper contact.
This discards excursions without having to invert a nonmonotone trace. -/
noncomputable section
namespace HitSlice
open Height Set

theorem appendChain {a b d : ℝ} {cs ds : List (Cell ℝ)}
    (h : Chain a b cs) (k : Chain b d ds) : Chain a d (cs ++ ds) := by
  induction h with
  | nil => exact k
  | cons x y _ ih => exact Chain.cons x y (ih k)

/-- A common subdivision for any finite set of real levels, with duplicates
and with exterior thresholds permitted. -/
theorem subdivide (xs : List ℝ) {a b : ℝ} (ab : a ≤ b) :
    ∃ cs : List (Cell ℝ), Chain a b cs ∧ ∀ c ∈ cs, ∀ x ∈ xs, Cut c x := by
  induction xs generalizing a b with
  | nil =>
    rcases ab.eq_or_lt with rfl|lt
    · exact ⟨[],.nil _,by simp⟩
    · let c : Cell ℝ := ⟨a,(a+b)/2,b⟩
      exact ⟨[c],.cons (c := c) (by dsimp [c]; linarith) (by dsimp [c]; linarith)
        (.nil _),by simp⟩
  | cons x xs ih =>
    by_cases mid : a < x ∧ x < b
    · obtain ⟨cs,h,hx⟩ := ih mid.1.le
      obtain ⟨ds,k,kx⟩ := ih mid.2.le
      refine ⟨cs ++ ds,appendChain h k,?_⟩
      intro c mc y my
      rcases List.mem_append.mp mc with m|m
      · rcases List.mem_cons.mp my with rfl|p
        · exact Or.inr (h.props.2.2.2 c m).2.2.2
        · exact hx c m y p
      · rcases List.mem_cons.mp my with rfl|p
        · exact Or.inl (k.props.2.2.2 c m).1
        · exact kx c m y p
    · obtain ⟨cs,h,hx⟩ := ih ab
      refine ⟨cs,h,?_⟩
      intro c mc y my
      rcases List.mem_cons.mp my with rfl|p
      · have := h.props.2.2.2 c mc
        unfold Cut
        grind
      · exact hx c mc y p

theorem uniqueCell {a b z : ℝ} {cs : List (Cell ℝ)} (h : Chain a b cs)
    {c d : Cell ℝ} (mc : c ∈ cs) (md : d ∈ cs)
    (hc : c.lo < z ∧ z ≤ c.hi) (hd : d.lo < z ∧ z ≤ d.hi) : c = d := by
  induction h with
  | nil => simp at mc
  | @cons e b es _ _ tail ih =>
    rcases List.mem_cons.mp mc with rfl|m
    · rcases List.mem_cons.mp md with rfl|n
      · rfl
      · have := (tail.props.2.2.2 d n).1
        exact False.elim (not_lt_of_ge (hc.2.trans this) hd.1)
    · rcases List.mem_cons.mp md with rfl|n
      · have := (tail.props.2.2.2 c m).1
        exact False.elim (not_lt_of_ge (hd.2.trans this) hc.1)
      · exact ih m n

/-- First upper crossing, including the case of equality at either endpoint. -/
theorem first {f : ℝ → ℝ} {a b y : ℝ} (ab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ y) (hb : y ≤ f b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ f t = y ∧ ∀ u, a ≤ u → u < t → f u < y := by
  let s := Icc a b ∩ f ⁻¹' Ici y
  have cp : IsCompact s := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t,⟨⟨at',tb⟩,yt⟩,least⟩ := cp.exists_isLeast ⟨b,⟨ab,le_rfl⟩,hb⟩
  change y ≤ f t at yt
  obtain ⟨v,⟨av,vt⟩,eq⟩ := intermediate_value_Icc at'
    (hf.mono (Icc_subset_Icc le_rfl tb)) (show y ∈ Icc (f a) (f t) from ⟨ha,yt⟩)
  have tv := least (show v ∈ s from ⟨⟨av,vt.trans tb⟩,eq.ge⟩)
  refine ⟨t,at',tb,by rwa [le_antisymm tv vt],?_⟩
  intro u au ut
  exact lt_of_not_ge fun yu => ut.not_ge (least ⟨⟨au,ut.le.trans tb⟩,yu⟩)

/-- The entire open interval lies in the *open* cell. This property is
what makes a single sample valid for a whole spatial run. -/
def Bracket {α : Type} [LinearOrder α] (f : α → ℝ) (a b : α) (c : Cell ℝ)
    (s p t : α) : Prop :=
  a ≤ s ∧ s < p ∧ p < t ∧ t ≤ b ∧ f s = c.lo ∧ f p = c.y ∧ f t = c.hi ∧
  ∀ u, s < u → u < t → c.lo < f u ∧ f u < c.hi

theorem crossing {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {c : Cell ℝ}
    (ha : f a ≤ c.lo) (l : c.lo < c.y) (r : c.y < c.hi) (hb : c.hi ≤ f b) :
    ∃ s p t, Bracket f a b c s p t := by
  obtain ⟨t,at',tb,ht,early⟩ := first ab hf (ha.trans (l.trans r).le) hb
  have ht' := hf.mono (Icc_subset_Icc (le_refl a) tb)
  let S := Icc a t ∩ f ⁻¹' Iic c.lo
  have cp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (ht'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s,⟨⟨as',st⟩,sl⟩,last⟩ := cp.exists_isGreatest ⟨a,⟨le_rfl,at'⟩,ha⟩
  change f s ≤ c.lo at sl
  have int := intermediate_value_Icc st (ht'.mono (Icc_subset_Icc as' le_rfl))
  obtain ⟨v,⟨sv,vt⟩,ev⟩ := int (show c.lo ∈ Icc (f s) (f t) from
    ⟨sl,ht.symm ▸ (l.trans r).le⟩)
  have vs := last (show v ∈ S from ⟨⟨as'.trans sv,vt⟩,ev.le⟩)
  have es : f s = c.lo := by rwa [le_antisymm sv vs]
  obtain ⟨p,⟨sp,pt⟩,ep⟩ := int (show c.y ∈ Icc (f s) (f t) from
    ⟨sl.trans l.le,ht.symm ▸ r.le⟩)
  refine ⟨s,p,t,as',sp.lt_of_ne ?_,pt.lt_of_ne ?_,tb,es,ep,ht,?_⟩
  · intro eq; rw [eq,ep] at es; exact l.ne es.symm
  · intro eq; rw [eq,ht] at ep; exact r.ne ep.symm
  · intro u su ut
    have au := as'.trans su.le
    exact ⟨lt_of_not_ge fun bad => su.not_ge (last ⟨⟨au,ut.le⟩,bad⟩),early u au ut⟩

end HitSlice
