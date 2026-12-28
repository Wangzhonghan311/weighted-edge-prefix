import GridGeom

/-! The second grid. The coordinate of time is the common adjusted
length. Within each early round we change to its own cumulative length.
On a constant adjusted plateau all these coordinates agree on both ends. -/
noncomputable section
namespace AltGrid
open GridGeom Cross
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ} {H : Type} [Fintype H]
variable (p : Table n H)

def earlyL (i : ℕ) (l : H) (s : Fin n) := (p.test i).X s l

/-- Cumulative early length continued at speed one on the 3B tail. -/
def coord (i : ℕ) (l : H) (x : ℝ) :=
  Linear.read (p.L l) (Linear.atTime (earlyL p i l)) x +
    (x - min x (Linear.atTime (p.L l) (Fin.last n)))

def position (e : Event H) := coord p e.early e.row (p.data.right e)
def bin (e : Event H) := ⌊position p e / (p.data.B e.n / 4)⌋₊
def key (e : Event H) := (e.early, e.row, e.n, bin p e)

def latest (e : Event H) : Prop :=
  ∀ f ∈ p.data.events, key p f = key p e → f.cell ≤ e.cell
def merged := p.data.events.filter (fun e => decide (latest p e))

variable {p} {i : ℕ} {l : H} {e f : Event H}
theorem lengths (h : p.History) (hi : i ≤ p.late) (l : H) (s : Fin n) :
    0 ≤ earlyL p i l s ∧ earlyL p i l s ≤ p.L l s := by
  have nest : ∀ j, i ≤ j → j ≤ p.late → (p.test i).X s l ≤ (p.test j).X s l := by
    intro j ij
    induction ij with
    | refl => exact fun _ => le_rfl
    | @step j ij ih =>
      intro hj
      exact (ih (Nat.le_of_succ_le hj)).trans (((h.step (j+1) hj).step s).dominates l)
  constructor
  · exact ((h.control i hi).next (h.rank_all i) (h.step i hi)).nonneg s l
  · refine (nest p.late hi le_rfl).trans ?_
    unfold Table.L Table.gridLength RadiusGeom.adjusted
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (h.apos _ _)

theorem full (h : p.History) (hi : i ≤ p.late) (l : H) (t : Fin (n+1)) :
    coord p i l (Linear.atTime (p.L l) t) = Linear.atTime (earlyL p i l) t := by
  have a := Linear.mono _ (h.nonneg l) (Fin.le_last t)
  unfold coord
  rw [min_eq_left a,sub_self,add_zero]
  apply Linear.at_full _ _ (h.nonneg l) (C := 1)
  intro s
  rw [Linear.next,add_sub_cancel_left,abs_of_nonneg (lengths h hi l s).1,one_mul]
  exact (lengths h hi l s).2

theorem change (h : p.History) (hi : i ≤ p.late) (l : H) {x y : ℝ}
    (hx : 0 ≤ x) (xy : x ≤ y) :
    coord p i l x ≤ coord p i l y ∧ coord p i l y - coord p i l x ≤ y - x := by
  let L := p.L l
  let R := Linear.atTime (earlyL p i l)
  have nn := h.nonneg l
  have sl (s : Fin n) : 0 ≤ Linear.slope L R s ∧ Linear.slope L R s ≤ 1 := by
    unfold Linear.slope R
    rw [Linear.next,add_sub_cancel_left]
    have a := lengths h hi l s
    refine ⟨div_nonneg a.1 (nn s),?_⟩
    rcases (nn s).eq_or_lt with z | pos
    · simp [L, ← z]
    · exact (div_le_iff₀ pos).mpr (by rw [one_mul]; exact a.2)
  have bound : 0 ≤ Linear.read L R y - Linear.read L R x ∧
      Linear.read L R y - Linear.read L R x ≤
        min y (Linear.atTime L (Fin.last n)) - min x (Linear.atTime L (Fin.last n)) := by
    unfold Linear.read
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
      ← Linear.total_used L (hx.trans xy),← Linear.total_used L hx,← Finset.sum_sub_distrib]
    constructor
    · apply Finset.sum_nonneg
      intro s _
      rw [← mul_sub]
      exact mul_nonneg (sl s).1 (sub_nonneg.mpr (Linear.used_mono L nn xy s))
    · apply Finset.sum_le_sum
      intro s _
      rw [← mul_sub]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (Linear.used_mono L nn xy s)) (sl s).2
  have tail : min y (Linear.atTime L (Fin.last n)) - min x (Linear.atTime L (Fin.last n)) ≤
      y - x := by simp only [min_def]; split_ifs <;> linarith
  unfold coord
  unfold R L at bound
  unfold L at tail
  constructor <;> linarith only [bound.1,bound.2,tail]

theorem mem_merged : e ∈ merged p ↔ e ∈ p.data.events ∧ latest p e := by
  simp [merged]

theorem exists_latest (he : e ∈ p.data.events) :
    ∃ f ∈ merged p, key p f = key p e ∧ e.cell ≤ f.cell := by
  let F := p.data.events.toFinset.filter (fun f => key p f = key p e)
  have mem : ∀ f, f ∈ F ↔ f ∈ p.data.events ∧ key p f = key p e := by
    intro f
    simp [F]
  have here := (mem e).mpr ⟨he,rfl⟩
  obtain ⟨f,hf,maxi⟩ := Finset.exists_max_image F Event.cell ⟨e,here⟩
  obtain ⟨hf',eq⟩ := (mem f).mp hf
  refine ⟨f,mem_merged.mpr ⟨hf',?_⟩,eq,maxi e here⟩
  intro g hg k
  exact maxi g ((mem g).mpr ⟨hg,k.trans eq⟩)

theorem fields (k : key p e = key p f) :
    e.early = f.early ∧ e.row = f.row ∧ e.n = f.n ∧ bin p e = bin p f := by
  simpa only [key,Prod.mk.injEq] using k

theorem unique (he : e ∈ merged p) (hf : f ∈ merged p) (k : key p e = key p f) : e = f := by
  obtain ⟨ae,be⟩ := mem_merged.mp he
  obtain ⟨af,bf⟩ := mem_merged.mp hf
  have hc := Nat.le_antisymm (bf e ae k) (be f af k.symm)
  obtain ⟨hi,hr,hn,_⟩ := fields k
  cases e; cases f
  simp_all only

#print axioms change
#print axioms exists_latest
#print axioms unique


/-- Pair charge before sampling. -/
def pair (p : Table n H) (i : ℕ) :=
  (merged p).filter (fun e => decide (e.early = i))

def Y (p : Table n H) (i : ℕ) := tot (pair p i) (fun e => p.data.B e.n)

theorem mem_pair : e ∈ pair p i ↔ e ∈ merged p ∧ e.early = i := by simp [pair]

theorem total_filter {A : Type} (xs : List A) (f : A → ℝ) (w : A → Bool) :
    tot (xs.filter w) f = tot xs (fun x => if w x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : w x <;> simp [hx, ih]

theorem merging (h : p.History) :
    tot (merged p) (fun e => p.data.B e.n) ≤ tot p.data.events (fun e => p.data.B e.n) := by
  rw [merged,total_filter]
  apply Cross.mono
  intro e _
  split
  · exact le_rfl
  · exact (dy_pos h.base _).le

/-- Arbitrary round IDs are allowed as long as the enumeration contains
no duplicate early indices. There need not be a label on every row. -/
theorem packed {I : Type} (h : p.History) (L : List I) (idx : I → ℕ)
    (nd : (L.map idx).Nodup) :
    tot L (fun i => Y p (idx i)) ≤ tot p.data.events (fun e => dy p.base e.n) := by
  apply le_trans _ (merging h)
  rw [← total_map L idx (Y p)]
  unfold Y pair
  simp_rw [total_filter]
  rw [Cross.swap]
  apply Cross.mono
  intro e _
  apply Cross.payOnce _ _ _ (dy_pos h.base e.n).le nd
  · intro i _
    split
    · exact le_rfl
    · exact (dy_pos h.base _).le
  · intro i _ j _ hi hj
    have a : e.early = i := by by_contra bad; simp [bad] at hi
    have b : e.early = j := by by_contra bad; simp [bad] at hj
    exact a.symm.trans b

theorem merged_bound (h : p.History) :
    tot (merged p) (fun e => p.data.B e.n) ≤ 2^127*(p.data.g : ℝ)^3*p.W :=
  (merging h).trans h.allLabels

theorem position_nn (h : p.History) (he : e ∈ p.data.events) : 0 ≤ position p e := by
  obtain ⟨w,hw,rfl⟩ := (p.data.mem_events).mp he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have o := h.origin v (h.chosen v hv)
  have ge := (Data.placement h.paths o).1
  have xy : (p.witness v).u ≤ p.data.right (p.data.label (p.witness v)) :=
    le_trans (le_add_of_nonneg_right (h.paths.wpos _).le) ge
  have z := (change h (h.chosen v hv).earlier.le v.row o.time xy).1
  have zz := Linear.mono _ (fun j => (lengths h (h.chosen v hv).earlier.le v.row j).1)
    (Fin.zero_le v.time)
  rw [Linear.first] at zz
  apply le_trans _ z
  change 0 ≤ coord p v.early v.row (Linear.atTime (p.L v.row) v.time)
  rw [full h (h.chosen v hv).earlier.le]
  exact zz

theorem bounds (h : p.History) (he : e ∈ p.data.events) :
    (bin p e : ℝ) * (p.data.B e.n / 4) ≤ position p e ∧
    position p e < ((bin p e : ℝ)+1) * (p.data.B e.n / 4) := by
  have w : 0 < p.data.B e.n / 4 := div_pos (dy_pos h.base _) (by norm_num)
  exact ⟨(le_div_iff₀ w).mp (Nat.floor_le (div_nonneg (position_nn h he) w.le)),
    (div_lt_iff₀ w).mp (Nat.lt_floor_add_one _)⟩

theorem drift (h : p.History) (he : e ∈ p.data.events) (hf : f ∈ merged p)
    (k : key p f = key p e) :
    p.data.right e ≤ p.data.right f ∧
    position p f < position p e + p.data.B e.n / 4 := by
  obtain ⟨_,_,hn,hb⟩ := fields k
  have cell := (mem_merged.mp hf).2 _ he k.symm
  have le : (e.cell : ℝ) ≤ f.cell := by exact_mod_cast cell
  have lo := (bounds h he).1
  have hi := (bounds h (mem_merged.mp hf).1).2
  rw [hn,hb] at hi
  constructor
  · unfold Data.right
    rw [hn]
    exact mul_le_mul_of_nonneg_right (add_le_add_left le _) (h.paths.wpos _).le
  · linarith only [hi,lo]

#print axioms packed
#print axioms merged_bound
#print axioms drift


variable {v : Visit n H}

def clockAt (p : Table n H) (v : Visit n H) (t : Fin (n+1)) :=
  Linear.atTime (earlyL p v.early v.row) t

omit [Fintype H] in
theorem elapsed (p : Table n H) (v : Visit n H) (ht : v.birth ≤ v.time) :
    clockAt p v v.time - clockAt p v v.birth =
      RadiusGeom.span (p.test v.early).X v.birth v.time v.row := by
  unfold clockAt Linear.atTime RadiusGeom.span earlyL
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  change (if s.val < v.time.val then _ else _) - (if s.val < v.birth.val then _ else _) =
    if v.birth.val ≤ s.val ∧ s.val < v.time.val then _ else _
  split_ifs <;> first | rfl | exact sub_zero _ | exact sub_self _ | omega

theorem delay (h : p.History) (s : p.Chosen v) :
    clockAt p v v.time - clockAt p v v.birth ≤
      D (p.T v.early) * (p.B v / 2^112) ∧
    p.d v.birth v.time v.y v.row ≤ p.B v / 2^112 := by
  have o := h.origin v s
  have test := o.passed v.early le_rfl s.earlier.le
  have bp : 0 < p.B v := dy_pos h.base _
  have small : (p.witness v).score ≤ p.B v / 2^112 := by
    change p.B v / 2^112 * (1 - 1 / (G (p.T p.late / 2) : ℝ)) ≤ _
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have d := Check.tinyDelay (show 0 ≤ K (p.T v.early) by unfold K; positivity)
    (small.trans (show p.B v / 2^112 ≤ p.B v by linarith only [bp])) s.high test
  rw [elapsed p v s.future]
  exact ⟨d.trans (mul_le_mul_of_nonneg_left small (h.dpos v.early).le),test.distance.trans small⟩

/-- An actual merged event, its support in early length, and the remaining
projection error allowance. The distance d here is the score distance. -/
structure Linked (p : Table n H) (v : Visit n H) (e : Event H) : Prop where
  pair_mem : e ∈ pair p v.early
  row : e.row = v.row
  scale : e.n = v.exponent
  sameBin : key p e = key p (p.keyOf v)
  subsequent : p.data.right (p.keyOf v) ≤ p.data.right e
  forward : clockAt p v v.time ≤ position p e
  extra : position p e - clockAt p v v.time < 2*p.data.width v.exponent + p.B v/4
  start : clockAt p v v.birth ≤ position p e
  support : position p e - clockAt p v v.birth < (D (p.T v.early))^2 * p.B v
  allowance : 64*p.B v + 13 * p.d v.birth v.time v.y v.row +
    (position p e - clockAt p v v.time) < 66*p.B v

theorem link (h : p.History) (hv : v ∈ p.visits) :
    ∃ f, Linked p v f := by
  have s := h.chosen v hv
  have he : p.keyOf v ∈ p.data.events :=
    p.data.mem_events.mpr ⟨_,List.mem_map.mpr ⟨_,hv,rfl⟩,rfl⟩
  obtain ⟨f,hf,k,_⟩ := exists_latest he
  obtain ⟨ie,row,sc,_⟩ := fields k
  change f.early = v.early at ie
  change f.row = v.row at row
  change f.n = v.exponent at sc
  obtain ⟨later,small⟩ := drift h he hf k
  change position p f < position p (p.keyOf v) + p.B v/4 at small
  have o := h.origin v s
  have bounds1 := Data.placement h.paths o
  have wp := h.paths.wpos v.exponent
  have left : (p.witness v).u ≤ p.data.right (p.keyOf v) :=
    (le_add_of_nonneg_right wp.le).trans bounds1.1
  have mv := change h s.earlier.le v.row o.time left
  have aft := (change h s.earlier.le v.row (o.time.trans left) later).1
  have cf : position p f = coord p v.early v.row (p.data.right f) := by
    unfold position
    rw [ie,row]
  have initial : coord p v.early v.row (p.witness v).u = clockAt p v v.time :=
    full h s.earlier.le _ _
  rw [initial] at mv
  have forward : clockAt p v v.time ≤ position p f := by
    rw [cf]
    exact mv.1.trans aft
  have up : position p (p.keyOf v) - clockAt p v v.time ≤
      p.data.right (p.keyOf v) - (p.witness v).u := mv.2
  have r : p.data.right (p.keyOf v) ≤ (p.witness v).u + 2*p.data.width v.exponent := bounds1.2
  have extra : position p f - clockAt p v v.time < 2*p.data.width v.exponent + p.B v/4 := by
    linarith only [small,up,r]
  have start : clockAt p v v.birth ≤ clockAt p v v.time :=
    Linear.mono _ (fun t => (lengths h s.earlier.le v.row t).1) s.future
  refine ⟨f,mem_pair.mpr ⟨hf,ie⟩,row,sc,k,later,forward,extra,start.trans forward,?_,?_⟩
  · have bp : 0 < p.B v := dy_pos h.base _
    have step : 2*p.data.width v.exponent ≤ p.B v := twice_mesh (h.rank_all p.late) bp
    have d := bigD (h.rank_all v.early)
    have quad : D (p.T v.early) + 2 ≤ D (p.T v.early)^2 := by nlinarith only [d]
    have lim := mul_le_mul_of_nonneg_right quad bp.le
    have pos := mul_nonneg (h.dpos v.early).le bp.le
    linarith only [extra,step,(delay h s).1,lim,pos,bp]
  · have bp : 0 < p.B v := dy_pos h.base _
    have step : 2*p.data.width v.exponent ≤ p.B v := twice_mesh (h.rank_all p.late) bp
    linarith only [extra,step,(delay h s).2,bp]

/-- No two rows for one mark collapse to a single label. -/
theorem distinct_rows (h : p.History) {m : Table.Mark n H} (rep : p.represented m) :
    ∃ g : Fin p.U → Event H, Function.Injective (fun i => (g i).row) ∧
      ∀ i, g i ∈ pair p m.early ∧ (g i).n = m.exponent ∧
        ∃ t, let v := m.visit (g i).row t
             v ∈ p.visits ∧ Linked p v (g i) := by
  obtain ⟨f,inj,vis⟩ := rep
  have each : ∀ i, ∃ e : Event H, e.row = f i ∧ e ∈ pair p m.early ∧ e.n = m.exponent ∧
        ∃ t, let v := m.visit e.row t
             v ∈ p.visits ∧ Linked p v e := by
    intro i
    obtain ⟨t,hv,_⟩ := vis i
    obtain ⟨e,li⟩ := link h hv
    have hr : e.row = f i := li.row
    exact ⟨e,hr,li.pair_mem,li.scale,t,by rw [hr]; exact ⟨hv,li⟩⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice each
  refine ⟨g,?_,fun i => (hg i).2⟩
  intro i j eq
  exact inj ((hg i).1.symm.trans (eq.trans (hg j).1))

#print axioms delay
#print axioms link
#print axioms distinct_rows


theorem pair_nd (p : Table n H) (i : ℕ) : (pair p i).Nodup :=
  List.Nodup.filter _ (List.Nodup.filter _ (List.nodup_dedup _))

/-- All labels of one row and scale lying in a window of length A*b.
Even the two endpoint bins are handled without an alignment assumption. -/
theorem window (h : p.History) (i : ℕ) (l : H) (r : ℕ) (z A : ℝ)
    (F : Finset (Event H))
    (cover : ∀ e ∈ F, e ∈ pair p i ∧ e.row = l ∧ e.n = r ∧
      z ≤ position p e ∧ position p e ≤ z + A*p.data.B r) :
    F.card ≤ 1 + ⌈4*A⌉₊ := by
  by_cases ne : F.Nonempty
  · obtain ⟨a,ha,first⟩ := Finset.exists_min_image F (bin p) ne
    let index := fun e => bin p e - bin p a
    let S := Finset.range (1 + ⌈4*A⌉₊)
    have maps : Set.MapsTo index (F : Set (Event H)) (S : Set ℕ) := by
      intro e he
      obtain ⟨me,_,en,_,up⟩ := cover e he
      obtain ⟨ma,_,an,lo,_⟩ := cover a ha
      have lowE := (bounds h (mem_merged.mp (mem_pair.mp me).1).1).1
      have highA := (bounds h (mem_merged.mp (mem_pair.mp ma).1).1).2
      rw [en] at lowE
      rw [an] at highA
      have bp : 0 < p.data.B r := dy_pos h.base r
      have cost := mul_le_mul_of_nonneg_right (Nat.le_ceil (4*A)) bp.le
      have lt : (bin p e : ℝ) < (bin p a : ℝ) + 1 + (⌈4*A⌉₊ : ℝ) := by
        apply lt_of_mul_lt_mul_right _ bp.le
        linarith only [cost,lowE,highA,lo,up]
      have lt' : bin p e < bin p a + 1 + ⌈4*A⌉₊ := by exact_mod_cast lt
      apply Finset.mem_range.mpr
      unfold index
      omega
    have inj : Set.InjOn index (F : Set (Event H)) := by
      intro e he f hf same
      obtain ⟨me,er,en,_⟩ := cover e he
      obtain ⟨mf,fr,fn',_⟩ := cover f hf
      obtain ⟨ee,ei⟩ := mem_pair.mp me
      obtain ⟨ff,fi⟩ := mem_pair.mp mf
      have be := first e he
      have bf := first f hf
      unfold index at same
      have bins : bin p e = bin p f := by omega
      apply unique ee ff
      simp only [key,ei,fi,er,fr,en,fn',bins]
    exact (Finset.card_le_card_of_injOn index maps inj).trans_eq (Finset.card_range _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    simp

/-- Support is the union of birth-to-representative intervals of all
original visits using this representative. Count labels, not visits. -/
def supports (p : Table n H) (e : Event H) (z : ℝ) : Prop :=
  ∃ v ∈ p.visits, Linked p v e ∧ clockAt p v v.birth ≤ z ∧ z ≤ position p e

def active (p : Table n H) (i : ℕ) (l : H) (r : ℕ) (z : ℝ) :=
  (pair p i).toFinset.filter (fun e => e.row = l ∧ e.n = r ∧ supports p e z)

theorem overlap (h : p.History) (i : ℕ) (l : H) (r : ℕ) (z : ℝ) :
    (active p i l r z).card ≤ 1 + ⌈4*(D (p.T i))^2⌉₊ := by
  apply window h i l r z
  intro e he
  obtain ⟨mem,er,en,v,_,li,lo,hi⟩ := Finset.mem_filter.mp he
  have pm := List.mem_toFinset.mp mem
  have vi : v.early = i := (mem_pair.mp li.pair_mem).2.symm.trans (mem_pair.mp pm).2
  have vn : v.exponent = r := li.scale.symm.trans en
  have bd := li.support
  rw [vi,Table.B,vn] at bd
  refine ⟨pm,er,en,hi,?_⟩
  change position p e ≤ z + _ * dy p.base r
  linarith only [bd,lo]

#print axioms overlap


section Assembly
open Rounds
variable {I E A S C X M F J : Type}

theorem same_bin {q : Table n H} (a : p.History) (b : q.History) (eq : p.late = q.late) :
    p.bin = q.bin := by
  have ranks : ∀ k, k ≤ p.late → p.T k = q.T k := by
    intro k
    induction k with
    | zero => intro _; rw [a.start,b.start]
    | succ k ih =>
      intro hk
      rw [a.half _ hk,b.half _ (by omega),ih (by omega)]
  unfold Table.bin
  rw [ranks _ le_rfl, eq]

theorem distinct_indices (L : List I) (tables : I → Table n H)
    (history : ∀ j ∈ L, (tables j).History)
    (order : L.Pairwise (fun i j => (tables i).bin < (tables j).bin)) :
    (L.map (fun i => (tables i).late)).Nodup := by
  induction L with
  | nil => simp
  | cons i is ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp order
    have sub : ∀ j ∈ is, (tables j).History :=
      fun j hj => history j (List.mem_cons_of_mem i hj)
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih sub tail⟩
    intro mem
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    exact (lt j hj).ne (same_bin (history i (by simp)) (sub _ hj) eq.symm)

/-- Every entry of the Y matrix is computed from a deduplicated second
grid. This update leaves all other numerical fields untouched. -/
def priced (b : Book I E A ℝ) (tables : I → Table n H) : Book I E A ℝ :=
  { b with Y := fun i j => Y (tables j) (tables i).late }

theorem core (b : Book I E A ℝ) (L : List I) (W : ℝ)
    (a : I → Diagonal M F J X S C ℝ) (tables : I → Table n H)
    (d : I → I → Draw S ℝ) (pieces : I → I → S → Pieces C ℝ)
    (pw : 0 ≤ W)
    (later : ∀ i ∈ L, tot L (b.slots i) ≤ b.g i)
    (both : ∀ i ∈ L, DiagOK (a i) (b.invU i) W (b.g i))
    (mixed : ∀ i ∈ L, ∀ j ∈ L, OffOK (priced b tables) i j W (d i j) (pieces i j))
    (history : ∀ j ∈ L, (tables j).History)
    (weight : ∀ j ∈ L, (tables j).W = W)
    (rank : ∀ j ∈ L, b.g j = ((tables j).data.g : ℝ))
    (inverse : ∀ j ∈ L, b.invU j = 1 / ((tables j).U : ℝ))
    (order : L.Pairwise (fun i j => (tables i).bin < (tables j).bin))
    (medium : I → ℝ) (hm : ∀ i ∈ L, medium i ≤ 2^126*W*scale b i) :
    tot L medium + tot L (fun i => (a i).heavy+(a i).light)
       + tot L (fun i => tot L (b.marks i)) ≤ 2^232*W := by
  refine Table.core (priced b tables) L W a tables d pieces pw later both mixed ?_
    history weight rank inverse order medium hm
  intro j hj
  exact packed (history j hj) L (fun i => (tables i).late)
    (distinct_indices L tables history order)

#print axioms core
end Assembly


/-- Resolve an adjusted coordinate into the last full time at or before
it and an offset. This also specifies the correct side of zero steps. -/
structure Stamp (p : Table n H) (e : Event H) (t : Fin (n+1)) (offset : ℝ) : Prop where
  here : Linear.atTime (p.L e.row) t + offset = p.data.right e
  nn : 0 ≤ offset
  last : ∀ u, Linear.atTime (p.L e.row) u ≤ p.data.right e → u ≤ t
  step : ∀ s : Fin n, t = s.castSucc → offset < p.L e.row s
  tail : t = Fin.last n → offset ≤ 3*p.top

theorem stamp (h : p.History) (he : e ∈ p.data.events) :
    ∃ t offset, Stamp p e t offset := by
  have pos : 0 ≤ p.data.right e := by
    unfold Data.right
    exact mul_nonneg (by positivity) (h.paths.wpos _).le
  have fit : p.data.right e ≤ p.rowLength e.row := by
    obtain ⟨w,hw,rfl⟩ := (p.data.mem_events).mp he
    have o := h.paths.source w hw
    exact (Data.placement h.paths o).2.trans o.room
  let F := Finset.univ.filter (fun t => Linear.atTime (p.L e.row) t ≤ p.data.right e)
  have mem : ∀ t, t ∈ F ↔ Linear.atTime (p.L e.row) t ≤ p.data.right e :=
    fun t => by simp [F]
  have zero : (0 : Fin (n+1)) ∈ F := (mem 0).mpr (by rw [Linear.first]; exact pos)
  obtain ⟨t,ht,mx⟩ := Finset.exists_max_image F id ⟨0,zero⟩
  have late : ∀ u, Linear.atTime (p.L e.row) u ≤ p.data.right e → u ≤ t :=
    fun u hu => mx u ((mem u).mpr hu)
  refine ⟨t,p.data.right e - Linear.atTime (p.L e.row) t,
    by ring,sub_nonneg.mpr ((mem t).mp ht),late,?_,?_⟩
  · intro s eq
    have gt : p.data.right e < Linear.atTime (p.L e.row) s.succ := by
      by_contra! bad
      have le := late _ bad
      rw [eq] at le
      exact Fin.castSucc_lt_succ.not_ge le
    rw [eq]
    rw [Linear.next] at gt
    linarith
  · intro eq
    rw [eq]
    unfold Table.rowLength at fit
    linarith

theorem stamp_order {t u : Fin (n+1)} {x y : ℝ} (s : Stamp p e t x) (r : Stamp p f u y)
    (same : e.row = f.row) (le : p.data.right e ≤ p.data.right f) :
    t < u ∨ t = u ∧ x ≤ y := by
  have a := s.here
  rw [same] at a
  have b := r.last t (by linarith only [le,a,s.nn])
  rcases b.eq_or_lt with eq | lt
  · rw [eq] at a
    exact Or.inr ⟨eq,by linarith only [a,r.here,le]⟩
  · exact Or.inl lt

/-- Supply the second-grid family from the same input as the first.
No preselected visit list is required. -/
theorem provision (p : Table n H) (base : 0 < p.base)
    (motion : RadiusGeom.Motion p.top p.motion p.d) {S : Fin (n+1) → H → ℝ} {X u}
    (run : RadiusGeom.Run p.top p.motion p.d u S X (p.chain (p.late+1)))
    (ms : List (Table.Mark n H)) (c : ∀ m ∈ ms, p.Crossing S m) :
    ∃ vs : List (Visit n H), let q := {p with visits := vs}
      q.History ∧
      (∀ m ∈ ms, ∃ g : Fin q.U → Event H, Function.Injective (fun i => (g i).row) ∧
        ∀ i, g i ∈ pair q m.early ∧ (g i).n = m.exponent ∧
          ∃ t, let v := m.visit (g i).row t
               v ∈ q.visits ∧ Linked q v (g i)) ∧
      (∀ e ∈ merged q, ∃ t x, Stamp q e t x) ∧
      tot (merged q) (fun e => q.data.B e.n) ≤ 2^127*(q.data.g : ℝ)^3*q.W := by
  obtain ⟨vs,hh,rep,_⟩ := Table.provision p base motion run ms c
  exact ⟨vs,hh,fun m hm => distinct_rows hh (rep m hm),
    fun _ he => stamp hh (mem_merged.mp he).1,merged_bound hh⟩

#print axioms stamp
#print axioms stamp_order
#print axioms provision

end AltGrid
end

