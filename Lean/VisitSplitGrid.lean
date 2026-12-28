import VisitSplit

/-! One collection of visits for each late round. The collection is made
before the second grid is split into pairs by early round. -/
noncomputable section
namespace VisitSplit
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom
open scoped Classical
set_option maxHeartbeats 1400000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

namespace Plan
variable (r : Plan u) (s : Finset (Ends v p L))

def midSet (i : ℕ) := s.filter (fun e => r.Medium e ∧ r.first e = i)
def sameSet (i : ℕ) := s.filter (fun e => r.Same e ∧ r.first e = i)
def mixSet (i k : ℕ) := s.filter (fun e =>
  r.Mixed e ∧ r.first e = i ∧ r.first (opposite e) = k)

def lateSet (k : ℕ) := s.filter (fun e => r.Mixed e ∧ r.first (opposite e) = k)
def batch (k : ℕ) := (r.lateSet s k).toList.map r.mark

theorem mix_iff (e : Ends v p L) (i k : ℕ) :
    e ∈ r.mixSet s i k ↔ e ∈ r.lateSet s k ∧ r.first e = i := by
  simp only [mixSet,lateSet,Finset.mem_filter]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b,d⟩,c⟩,fun ⟨⟨a,b,d⟩,c⟩ => ⟨a,b,c,d⟩⟩

theorem mix_order {e : Ends v p L} {i k : ℕ} (h : e ∈ r.mixSet s i k) :
    i < k ∧ k ≤ r.last := by
  obtain ⟨_,hm,rfl,rfl⟩ := Finset.mem_filter.mp h
  exact ⟨hm.2,r.valid _⟩

theorem all_cross (k : ℕ) :
    ∀ w ∈ r.batch s k, (r.raw k).Crossing (afterRadius r.last r.tests k) w := by
  intro w hw
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
  obtain ⟨_,mix,rfl⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp he)
  exact r.crossing e mix

/-- The actual visit list is chosen once, using all early rounds together. -/
theorem supply (k : ℕ) (hk : k ≤ r.last) :
    ∃ vs, let q := table (bounded u) r.B r.b r.tests k vs
          q.History ∧ ∀ e ∈ r.lateSet s k, q.represented (r.mark e) := by
  obtain ⟨vs,hh,_,rep,_⟩ := r.run.provision k hk (r.batch s k) (r.all_cross s k)
  exact ⟨vs,hh,fun e he => rep _ (List.mem_map.mpr ⟨e,Finset.mem_toList.mpr he,rfl⟩)⟩

def visits (k : ℕ) : List (Visit n (Active p L)) :=
  if hk : k ≤ r.last then (r.supply s k hk).choose else []

def tables (k : ℕ) := table (bounded u) r.B r.b r.tests k (r.visits s k)

theorem realized (k : ℕ) : r.tables s k = table (bounded u) r.B r.b r.tests k (r.visits s k) :=
  rfl

theorem table_spec {k : ℕ} (hk : k ≤ r.last) :
    (r.tables s k).History ∧ ∀ e ∈ r.lateSet s k, (r.tables s k).represented (r.mark e) := by
  rw [tables,visits,dite_eq_left hk]
  exact (r.supply s k hk).choose_spec

theorem history {k : ℕ} (hk : k ≤ r.last) : (r.tables s k).History :=
  (r.table_spec s hk).1

theorem budget_eq (k : ℕ) : (r.tables s k).W = RealTree.budget p L r.B :=
  table_budget _ _ _ _ _ _

theorem represented {e : Ends v p L} {i k : ℕ} (he : e ∈ r.mixSet s i k) :
    (r.tables s k).represented (r.mark e) :=
  (r.table_spec s (r.mix_order s he).2).2 e ((r.mix_iff s e i k).mp he).1

/-- Even after merging, every mixed mark has U distinct physical rows of
the right pair and weight. Each link starts at the opposite endpoint. -/
theorem labels {e : Ends v p L} {i k : ℕ} (he : e ∈ r.mixSet s i k) :
    let q := r.tables s k
    ∃ g : Fin q.U → Event (Active p L), Function.Injective (fun j => (g j).row) ∧
      ∀ j, g j ∈ AltGrid.pair q i ∧ (g j).n = r.idx e.1 ∧ q.data.B (g j).n = sizeAt u e ∧
        ∃ t, let w := (r.mark e).visit (g j).row t
             w ∈ q.visits ∧ q.Chosen w ∧ AltGrid.Linked q w (g j) := by
  have hh := r.history s (r.mix_order s he).2
  obtain ⟨g,inj,ok⟩ := AltGrid.distinct_rows hh (r.represented s he)
  refine ⟨g,inj,?_⟩
  intro j
  obtain ⟨mem,ex,t,hv,li⟩ := ok j
  refine ⟨?_,ex,?_,t,hv,hh.chosen _ hv,li⟩
  · rw [← ((r.mix_iff s e i k).mp he).2]
    exact mem
  · rw [ex]; exact r.scales.dyadic _

theorem merged {k : ℕ} (hk : k ≤ r.last) :
    let q := r.tables s k
    (∀ e ∈ AltGrid.merged q, ∃ t x, AltGrid.Stamp q e t x) ∧
    Cross.tot (AltGrid.merged q) (fun e => q.data.B e.n) ≤
      2^127 * (q.data.g : ℝ)^3 * RealTree.budget p L r.B := by
  have hh := r.history s hk
  have hb := AltGrid.merged_bound hh
  rw [r.budget_eq s] at hb
  exact ⟨fun _ he => AltGrid.stamp hh (AltGrid.mem_merged.mp he).1,hb⟩

#print axioms supply
#print axioms table_spec
#print axioms labels
#print axioms merged
end Plan
end VisitSplit
end
