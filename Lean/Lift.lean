import Signing

/-!
Corollary 2 (proof.tex, lines 67–83). We work in the ordered commutative
ring setting of Signing, with an explicit half. Finite row types are given
by duplicate-free exhaustive lists with at least two distinct rows.
The two-sparse hypothesis is a support condition and a genuine sum of
absolute values over this list. No ordering or sign of the entries is given.
-/

open Lean.Grind Std Signing

namespace Lift

variable {I R : Type}

def Rows (r : List I) : Prop :=
  r.Nodup ∧ (∀ i, i ∈ r) ∧ ∃ i j : I, i ≠ j

def doubleRows (r : List I) : List (I ⊕ I) :=
  r.map Sum.inl ++ r.map Sum.inr

theorem Rows.double {r : List I} (hr : Rows r) : Rows (doubleRows r) := by
  rcases hr with ⟨nd, all, i, j, _⟩
  refine ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, .inl i, .inr i, Sum.inl_ne_inr⟩
  · exact List.pairwise_map.mpr (nd.imp fun h e => h (Sum.inl.inj e))
  · exact List.pairwise_map.mpr (nd.imp fun h e => h (Sum.inr.inj e))
  · intro a ha b hb
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    exact Sum.inl_ne_inr
  · intro k
    cases k <;> simp [doubleRows, all]

variable [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

def Weight (a : R) : Prop := 0 ≤ a ∧ a + a ≤ 1

def edge [DecidableEq I] (i j : I) (a c : R) (k : I) : R :=
  (if k = i then a else 0) - (if k = j then c else 0)

def Edge [DecidableEq I] (u : I → R) : Prop :=
  ∃ i j a c, i ≠ j ∧ Weight a ∧ Weight c ∧ u = edge i j a c

def Supported (v : I → R) (i j : I) : Prop :=
  ∀ k, k ≠ i → k ≠ j → v k = 0

def mag [DecidableLE R] (x : R) : R := if 0 ≤ x then x else -x

def l1 [DecidableLE R] (r : List I) (v : I → R) : R :=
  (r.map fun k => mag (v k)).sum

def Two [DecidableLE R] (r : List I) (v : I → R) : Prop :=
  (∃ i j, Supported v i j) ∧ l1 r v ≤ 1

section Input

variable [DecidableLE R] [DecidableEq I] {r : List I} {v : I → R}

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableLE R] in
private theorem sum_perm {s t : List R} (p : s.Perm t) : s.sum = t.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [DecidableEq I] in
private theorem l1_zero (s : List I) (h : ∀ k ∈ s, v k = 0) : l1 s v = 0 := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    rcases List.forall_mem_cons.mp h with ⟨hk, hs⟩
    change mag (v k) + l1 s v = 0
    rw [hk, ih hs]
    unfold mag
    split <;> grind

theorem l1_pair (hr : Rows r) {i j : I} (hne : i ≠ j) (supp : Supported v i j) :
    l1 r v = mag (v i) + mag (v j) := by
  have p := List.perm_cons_erase (hr.2.1 i)
  have q := List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hne)).mpr (hr.2.1 j))
  have perm := p.trans (q.cons i)
  have nd := perm.nodup_iff.mp hr.1
  have zero : l1 ((r.erase i).erase j) v = 0 := by
    apply l1_zero
    intro k hk
    apply supp
    · intro e
      exact (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem j (e ▸ hk))
    · intro e
      exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (e ▸ hk)
  unfold l1
  rw [sum_perm (perm.map (fun k => mag (v k)))]
  change mag (v i) + (mag (v j) + l1 ((r.erase i).erase j) v) = _
  rw [zero]
  grind

theorem edge_two (hr : Rows r) (h : Edge v) : Two r v := by
  rcases h with ⟨i, j, a, c, hij, ⟨ha, ha'⟩, ⟨hc, hc'⟩, rfl⟩
  have supp : Supported (edge i j a c) i j := by
    intro k hi hj
    simp [edge, hi, hj]
    grind
  refine ⟨⟨i, j, supp⟩, ?_⟩
  rw [l1_pair hr hij supp]
  simp only [mag, edge, hij, Ne.symm hij]
  split <;> split <;> grind

/-- Padding a singleton or zero column needs no new nonzero entry. -/
theorem ordered_pair (hr : Rows r) (h : Two r v) :
    ∃ i j, i ≠ j ∧ Supported v i j ∧
      mag (v j) ≤ mag (v i) ∧ mag (v i) + mag (v j) ≤ 1 := by
  rcases h with ⟨⟨i, j, supp⟩, norm⟩
  have aux : ∃ k, i ≠ k ∧ Supported v i k := by
    by_cases e : i = j
    · subst j
      rcases hr.2.2 with ⟨a, b, ab⟩
      by_cases ia : i = a
      · exact ⟨b, ia.symm ▸ ab, fun k hi _ => supp k hi hi⟩
      · exact ⟨a, ia, fun k hi _ => supp k hi hi⟩
    · exact ⟨j, e, supp⟩
  rcases aux with ⟨k, ik, sk⟩
  rw [l1_pair hr ik sk] at norm
  rcases le_total (a := mag (v k)) (b := mag (v i)) with ki | ik'
  · exact ⟨i, k, ik, sk, ki, norm⟩
  · exact ⟨k, i, Ne.symm ik, fun t h₁ h₂ => sk t h₂ h₁, ik', by grind⟩

end Input

/-- The two copies are f and g, in that order. -/
def project (x : I ⊕ I → R) (i : I) : R := 2 * x (.inl i) - x (.inr i)

theorem project_bound {B : R} {x : I ⊕ I → R} (h : Within B x) :
    Within (3 * B) (project x) := by
  intro i
  have hf := h (.inl i)
  have hg := h (.inr i)
  unfold project
  grind

private theorem orient [DecidableLE R] {x y : R}
    (ord : mag y ≤ mag x) (norm : mag x + mag y ≤ 1) :
    ∃ d : Bool, 0 ≤ sign d * x ∧ sign d * x ≤ 1 ∧
      -1 ≤ sign d * y + sign d * y ∧ sign d * y + sign d * y ≤ 1 := by
  unfold mag at ord norm
  by_cases hx : 0 ≤ x
  · refine ⟨true, ?_⟩
    simp only [sign, hx, ↓reduceIte] at *
    split at ord <;> grind
  · refine ⟨false, ?_⟩
    simp only [sign, hx, ↓reduceIte, Bool.false_eq_true] at *
    split at ord <;> grind

private theorem halve {half a : R} (eq : half + half = 1)
    (lo : 0 ≤ a) (hi : a ≤ 1) : Weight (half * a) ∧ half * a + half * a = a := by
  have twice : half * a + half * a = a := by
    rw [show half * a + half * a = (half + half) * a by grind, eq]
    grind
  exact ⟨⟨by grind, by grind⟩, twice⟩

section Column

variable [DecidableEq I] {v : I → R}

/-- Realize a pre-oriented column. A zero second coefficient uses the
other copy, so the edge remains legal even when both weights are zero. -/
private theorem make_edge (half : R) (eq : half + half = 1)
    {i j : I} (ij : i ≠ j) (supp : Supported v i j) (d : Bool)
    (lo : 0 ≤ sign d * v i) (hi : sign d * v i ≤ 1)
    (clo : -1 ≤ sign d * v j + sign d * v j)
    (chi : sign d * v j + sign d * v j ≤ 1) :
    ∃ u : I ⊕ I → R, Edge u ∧ ∀ k, project u k = sign d * v k := by
  obtain ⟨wa, twice⟩ := halve eq lo hi
  by_cases hc : 0 ≤ sign d * v j
  · refine ⟨edge (.inl i) (.inr j) (half * (sign d * v i)) (sign d * v j),
      ⟨_, _, _, _, Sum.inl_ne_inr, wa, ⟨hc, chi⟩, rfl⟩, ?_⟩
    intro k
    by_cases ki : k = i
    · subst k
      simp [project, edge, ij]
      grind
    by_cases kj : k = j
    · subst k
      simp [project, edge, Ne.symm ij]
      grind
    simp [project, edge, ki, kj, supp k ki kj]
    grind
  · obtain ⟨wc, twice'⟩ := halve (a := -(sign d * v j)) eq (by grind) (by grind)
    refine ⟨edge (.inl i) (.inl j) (half * (sign d * v i)) (half * -(sign d * v j)),
      ⟨_, _, _, _, fun e => ij (Sum.inl.inj e), wa, wc, rfl⟩, ?_⟩
    intro k
    by_cases ki : k = i
    · subst k
      simp [project, edge, ij]
      grind
    by_cases kj : k = j
    · subst k
      simp [project, edge, Ne.symm ij]
      grind
    simp [project, edge, ki, kj, supp k ki kj]
    grind

theorem lift_column [DecidableLE R] (half : R) (eq : half + half = 1)
    {r : List I} (hr : Rows r) (h : Two r v) :
    ∃ (d : Bool) (u : I ⊕ I → R), Edge u ∧ ∀ k, project u k = sign d * v k := by
  obtain ⟨i, j, ij, supp, ord, norm⟩ := ordered_pair hr h
  obtain ⟨d, lo, hi, clo, chi⟩ := orient ord norm
  exact ⟨d, make_edge half eq ij supp d lo hi clo chi⟩

end Column

/-! A sequence is lifted before the edge signing is obtained. The list ds
is fixed by this lift and cannot depend on the prefix or edge signs. -/

inductive Lifts [DecidableEq I] :
    List (I → R) → List Bool → List (I ⊕ I → R) → Prop
  | nil : Lifts [] [] []
  | cons {v u d vs ds us} (legal : Edge u)
      (proj : ∀ k, project u k = sign d * v k)
      (rest : Lifts vs ds us) : Lifts (v :: vs) (d :: ds) (u :: us)

section Sequence

variable [DecidableEq I] {vs : List (I → R)} {ds : List Bool}
  {us : List (I ⊕ I → R)}

theorem lift_sequence [DecidableLE R] (half : R) (eq : half + half = 1)
    {r : List I} (hr : Rows r) (h : ∀ v ∈ vs, Two r v) :
    ∃ ds us, Lifts vs ds us := by
  induction vs with
  | nil => exact ⟨[], [], .nil⟩
  | cons v vs ih =>
    rcases List.forall_mem_cons.mp h with ⟨hv, hs⟩
    obtain ⟨d, u, legal, proj⟩ := lift_column half eq hr hv
    obtain ⟨ds, us, rest⟩ := ih hs
    exact ⟨d :: ds, u :: us, .cons legal proj rest⟩

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem Lifts.valid (h : Lifts vs ds us) :
    ds.length = vs.length ∧ us.length = vs.length ∧ ∀ u ∈ us, Edge u := by
  induction h with
  | nil => simp
  | cons legal _ _ ih =>
    exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2.1,
      List.forall_mem_cons.mpr ⟨legal, ih.2.2⟩⟩

end Sequence

/-- Equality of bits encodes multiplication of signs. -/
def backSign (s d : Bool) : Bool := s == d

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sign_back (s d : Bool) :
    (sign (backSign s d) : R) = sign s * sign d := by
  cases s <;> cases d <;> simp [backSign, sign] <;> grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem project_step {v : I → R} {u : I ⊕ I → R} {d : Bool}
    (proj : ∀ k, project u k = sign d * v k) (s : Bool) (x : I ⊕ I → R) :
    step (project x) v (sign (backSign s d)) = project (step x u (sign s)) := by
  funext k
  have mul := congrArg (fun t : R => sign s * t) (proj k)
  rw [sign_back]
  unfold project step at *
  grind

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
/-- Every signing of the lifted list gives one signing of exactly the
input list. The identity holds simultaneously at all cuts, even with
an arbitrary starting state upstairs. -/
theorem Lifts.pull [DecidableEq I] {vs : List (I → R)} {ds : List Bool}
    {us : List (I ⊕ I → R)} (h : Lifts vs ds us)
    {w : Word (I ⊕ I) R} (hw : w.map Prod.fst = us) :
    ∃ z : Word I R, z.map Prod.fst = vs ∧
      z.map Prod.snd = List.zipWith backSign (w.map Prod.snd) ds ∧
      ∀ k x, run (z.take k) (project x) = project (run (w.take k) x) := by
  induction h generalizing w with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp hw
    exact ⟨[], rfl, rfl, by simp [run]⟩
  | @cons v u d vs ds us legal proj rest ih =>
    obtain ⟨⟨u', s⟩, w', rfl, he, hw'⟩ := List.map_eq_cons_iff.mp hw
    change u' = u at he
    subst u'
    obtain ⟨z, hz, signs, runs⟩ := ih hw'
    refine ⟨(v, backSign s d) :: z, by simp [hz], by simp [signs], ?_⟩
    intro k x
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, run, project_step proj, runs]

/-- The prefix part of Signing.oneSigning, including both end cuts. -/
def Good (B : R) (w : Word I R) : Prop :=
  ∀ a c, w = a ++ c → Within B (run a (fun _ => 0))

def HasSigning (B : R) (vs : List (I → R)) : Prop :=
  ∃ w : Word I R, w.map Prod.fst = vs ∧ Good B w

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem project_zero :
    project (fun _ : I ⊕ I => (0 : R)) = (fun _ => 0) := by
  funext i
  unfold project
  grind

theorem Lifts.transfer [DecidableEq I] {vs : List (I → R)} {ds : List Bool}
    {us : List (I ⊕ I → R)} {B : R} (h : Lifts vs ds us)
    (upstairs : HasSigning B us) : HasSigning (3 * B) vs := by
  obtain ⟨w, hw, good⟩ := upstairs
  obtain ⟨z, hz, _, runs⟩ := h.pull hw
  refine ⟨z, hz, ?_⟩
  intro a c splitAt
  have bound := good (w.take a.length) (w.drop a.length) (List.take_append_drop _ _).symm
  have same := runs a.length (fun _ => 0)
  rw [project_zero, splitAt, List.take_left] at same
  rw [same]
  exact project_bound bound

/-- Uniform bounds at a fixed length. The row type and the sequence may
vary, and the signing may depend on the entire ordered sequence. -/
def EdgeBound (n : Nat) (B : R) : Prop :=
  ∀ (I : Type) [DecidableEq I] (r : List I), Rows r →
    ∀ vs : List (I → R), vs.length = n → (∀ v ∈ vs, Edge v) → HasSigning B vs

def TwoBound [DecidableLE R] (n : Nat) (B : R) : Prop :=
  ∀ (I : Type) [DecidableEq I] (r : List I), Rows r →
    ∀ vs : List (I → R), vs.length = n → (∀ v ∈ vs, Two r v) → HasSigning B vs

variable {n : Nat} {B : R}

private theorem edge_nonneg (h : EdgeBound n B) : 0 ≤ B := by
  have rows : Rows [true, false] := by
    refine ⟨by simp, ?_, true, false, by decide⟩
    intro i
    cases i <;> simp
  have zero : Edge (fun _ : Bool => (0 : R)) := by
    refine ⟨true, false, 0, 0, by decide, ⟨by grind, by grind⟩,
      ⟨by grind, by grind⟩, ?_⟩
    funext i
    simp [edge]
    grind
  obtain ⟨w, _, good⟩ := h Bool _ rows
    (List.replicate n (fun _ => 0)) List.length_replicate (by
      intro v hv
      rw [(List.mem_replicate.mp hv).2]
      exact zero)
  exact (good [] w rfl true).2

section Bounds
variable [DecidableLE R]

/-- Inclusion, i.e. the direction E(n) ≤ P₂(n). -/
theorem inclusion (h : TwoBound n B) : EdgeBound n B := by
  intro I inst r hr vs len edges
  exact h I r hr vs len fun v hv => edge_two hr (edges v hv)

/-- The reduction at *any* length, including zero, for *any* edge bound.
The application of the edge bound is at the same n on the doubled rows. -/
theorem triple (half : R) (eq : half + half = 1) (h : EdgeBound n B) :
    TwoBound n (3 * B) := by
  intro I inst r hr vs len two
  obtain ⟨ds, us, lift⟩ := lift_sequence half eq hr two
  obtain ⟨_, size, legal⟩ := lift.valid
  exact lift.transfer (h (I ⊕ I) (doubleRows r) hr.double us (size.trans len) legal)

/-- Least uniform bound, the worst optimal value when it exists. -/
def Best (bound : R → Prop) (b : R) : Prop :=
  bound b ∧ ∀ c, bound c → b ≤ c

/-- The main theorem enters only as a hypothesis. -/
def Main (C : R) : Prop := ∀ n : Nat, 1 ≤ n → EdgeBound n C

omit [DecidableLE R] in
/-- The paper assumes n ≥ 1. The empty list also works, since applying the
hypothesis at length one to zero columns already forces C ≥ 0. -/
theorem Main.all_lengths {C : R} (h : Main C) (n : Nat) : EdgeBound n C := by
  cases n with
  | succ k => exact h (k + 1) (by omega)
  | zero =>
    have hc := edge_nonneg (h 1 (by decide))
    intro I inst r hr vs len _
    obtain rfl := List.eq_nil_of_length_eq_zero len
    refine ⟨[], rfl, ?_⟩
    intro a c cut i
    have ha : a = [] := (List.append_eq_nil_iff.mp cut.symm).1
    rw [ha, run]
    exact ⟨by grind, hc⟩

theorem from_main (half : R) (eq : half + half = 1)
    (main : Main ((2 : R) ^ 320)) (n : Nat) :
    TwoBound n (3 * ((2 : R) ^ 320)) :=
  triple half eq (main.all_lengths n)

theorem corollary2 (half : R) (eq : half + half = 1)
    (main : Main ((2 : R) ^ 320)) {E P : R}
    (hE : Best (EdgeBound n) E) (hP : Best (TwoBound n) P) :
    E ≤ P ∧ P ≤ 3 * E ∧ 3 * E ≤ 3 * ((2 : R) ^ 320) := by
  have last := hE.2 _ (main.all_lengths n)
  exact ⟨hE.2 _ (inclusion hP.1), hP.2 _ (triple half eq hE.1),
    OrderedRing.mul_le_mul_of_nonneg_left last (by grind)⟩

end Bounds

/-!
Worst optimal values. The preceding reduction does not need completeness.
For the literal numerical chain we also show how to obtain both least
uniform bounds assuming the greatest-lower-bound property of the scalars.

A fixed finite input has just finitely many signings. At an infimum of
feasible bounds, repeatedly retain one of the two possible first signs
without changing the infimum. For the resulting fixed word each prefix
constraint is a closed inequality. This avoids assuming an optimal
signing or interchanging an infimum with an existential quantifier.
-/

def IsGLB (s : R → Prop) (b : R) : Prop :=
  (∀ c, s c → b ≤ c) ∧ ∀ l, (∀ c, s c → l ≤ c) → l ≤ b

def HasInfima (R : Type) [LE R] : Prop :=
  ∀ s : R → Prop, (∃ c, s c) → (∃ l, ∀ c, s c → l ≤ c) → ∃ b, IsGLB s b

omit [CommRing R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
private theorem keep_bit {s : R → Prop} (inf : IsGLB s B) (p : Bool → R → Prop)
    (cover : ∀ c, s c → ∃ d, p d c) :
    ∃ d, IsGLB (fun c => s c ∧ p d c) B := by
  have lower (d : Bool) : ∀ c, s c ∧ p d c → B ≤ c := fun c hc => inf.1 c hc.1
  by_cases t : IsGLB (fun c => s c ∧ p true c) B
  · exact ⟨true, t⟩
  refine ⟨false, lower false, ?_⟩
  intro l hl
  apply Classical.byContradiction
  intro bad
  apply t
  refine ⟨lower true, ?_⟩
  intro m hm
  rcases le_total (a := m) (b := l) with ml | lm
  · apply inf.2
    intro c hc
    obtain ⟨d, hd⟩ := cover c hc
    cases d
    · exact le_trans ml (hl c ⟨hc, hd⟩)
    · exact hm c ⟨hc, hd⟩
  · exfalso
    apply bad
    apply inf.2
    intro c hc
    obtain ⟨d, hd⟩ := cover c hc
    cases d
    · exact hl c ⟨hc, hd⟩
    · exact le_trans lm (hm c ⟨hc, hd⟩)

omit [CommRing R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
private theorem finite_signs (vs : List (I → R)) (P : Word I R → R → Prop)
    (closed : ∀ w s, IsGLB s B → (∀ c, s c → P w c) → P w B)
    (s : R → Prop) (inf : IsGLB s B)
    (ok : ∀ c, s c → ∃ w, w.map Prod.fst = vs ∧ P w c) :
    ∃ w, w.map Prod.fst = vs ∧ P w B := by
  induction vs generalizing P s with
  | nil =>
    refine ⟨[], rfl, closed [] s inf ?_⟩
    intro c hc
    obtain ⟨w, hw, good⟩ := ok c hc
    obtain rfl := List.map_eq_nil_iff.mp hw
    exact good
  | cons v vs ih =>
    let p := fun (d : Bool) (c : R) => ∃ w : Word I R,
      w.map Prod.fst = vs ∧ P ((v, d) :: w) c
    have cover : ∀ c, s c → ∃ d, p d c := by
      intro c hc
      obtain ⟨w, hw, good⟩ := ok c hc
      obtain ⟨⟨v', d⟩, w', rfl, he, hw'⟩ := List.map_eq_cons_iff.mp hw
      change v' = v at he
      subst v'
      exact ⟨d, w', hw', good⟩
    obtain ⟨d, hd⟩ := keep_bit inf p cover
    obtain ⟨w, hw, good⟩ := ih (fun w => P ((v, d) :: w))
      (fun w => closed _) _ hd (fun _ h => h.2)
    exact ⟨(v, d) :: w, by simp [hw], good⟩

theorem signing_at_inf {s : R → Prop} (inf : IsGLB s B) {vs : List (I → R)}
    (ok : ∀ c, s c → HasSigning c vs) : HasSigning B vs := by
  refine finite_signs vs (fun w c => Good c w) ?_ s inf ok
  intro w t ht h a b splitAt i
  have upper := ht.2 (run a (fun _ => 0) i) fun c hc => (h c hc a b splitAt i).2
  have lower := ht.2 (-(run a (fun _ => 0) i)) fun c hc => by
    have lo := (h c hc a b splitAt i).1
    grind
  grind

/-- Pointwise interpretation of the uniform bounds. For each individual
input, feasibility at B means that its minimum, attained by one word,
is at most B. Thus taking the least uniform bound takes the least upper
bound of the individual optima, even over unbounded finite dimensions. -/
theorem optimal_iff (complete : HasInfima R) {r : List I} (hr : Rows r)
    {vs : List (I → R)} :
    HasSigning B vs ↔ ∃ b : R, Best (fun c => HasSigning c vs) b ∧ b ≤ B := by
  constructor
  · intro feasible
    obtain ⟨i, _, _⟩ := hr.2.2
    have nonneg (c : R) (hc : HasSigning c vs) : 0 ≤ c := by
      obtain ⟨w, _, good⟩ := hc
      exact (good [] w rfl i).2
    obtain ⟨b, hb⟩ := complete (fun c => HasSigning c vs) ⟨B, feasible⟩ ⟨0, nonneg⟩
    exact ⟨b, ⟨signing_at_inf hb (fun _ h => h), hb.1⟩, hb.1 B feasible⟩
  · rintro ⟨b, ⟨⟨w, hw, good⟩, _⟩, le⟩
    refine ⟨w, hw, ?_⟩
    intro a c cut i
    have h := good a c cut i
    grind

/-- The numerical worst optimal bounds exist under the indicated order
completeness assumption. No supremum over dimensions is assumed attained
by a particular instance. -/
theorem best_bounds [DecidableLE R] (complete : HasInfima R)
    (half : R) (eq : half + half = 1) (h : EdgeBound n B) :
    ∃ E P : R, Best (EdgeBound n) E ∧ Best (TwoBound n) P := by
  obtain ⟨E, he⟩ := complete (EdgeBound n) ⟨B, h⟩ ⟨0, fun _ hc => edge_nonneg hc⟩
  obtain ⟨P, hp⟩ := complete (TwoBound n) ⟨_, triple half eq h⟩
    ⟨0, fun _ hc => edge_nonneg (inclusion hc)⟩
  refine ⟨E, P, ⟨?_, he.1⟩, ⟨?_, hp.1⟩⟩
  · intro I inst r hr vs len legal
    exact signing_at_inf he fun c hc => hc I r hr vs len legal
  · intro I inst r hr vs len legal
    exact signing_at_inf hp fun c hc => hc I r hr vs len legal

/-- Full chain for every length, including zero. Std supplies no concrete real
line here. The ordered ring, half and completeness are parameters, as is
the edge theorem. For the transfer alone see triple and from_main. -/
theorem corollary2_exists [DecidableLE R] (complete : HasInfima R)
    (half : R) (eq : half + half = 1) (main : Main ((2 : R) ^ 320))
    (n : Nat) :
    ∃ E P : R, Best (EdgeBound n) E ∧ Best (TwoBound n) P ∧
      E ≤ P ∧ P ≤ 3 * E ∧ 3 * E ≤ 3 * ((2 : R) ^ 320) := by
  obtain ⟨E, P, hE, hP⟩ := best_bounds complete half eq (main.all_lengths n)
  exact ⟨E, P, hE, hP, corollary2 half eq main hE hP⟩

#print axioms l1_pair
#print axioms lift_column
#print axioms lift_sequence
#print axioms sign_back
#print axioms Lifts.pull
#print axioms Lifts.transfer
#print axioms inclusion
#print axioms triple
#print axioms Main.all_lengths
#print axioms from_main
#print axioms corollary2
#print axioms signing_at_inf
#print axioms optimal_iff
#print axioms best_bounds
#print axioms corollary2_exists

end Lift
