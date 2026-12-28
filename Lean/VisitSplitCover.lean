import VisitSplitGrid

/-! Exact coverage of the fixed set of oriented marks. No assumption on
the signs of the summands, and no change to the two indices of a pair. -/
noncomputable section
namespace VisitSplit
open EdgePrefix EdgePrefix.RealTree RunInput GridGeom
open scoped Classical
set_option maxHeartbeats 1400000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L : ℝ}
  {u : UnitGroup v p L}

namespace Plan
variable (r : Plan u) (s : Finset (Ends v p L))
open Cross

def ids := (List.range (r.last + 1)).reverse

theorem mem_ids {i : ℕ} : i ∈ r.ids ↔ i ≤ r.last := by
  rw [ids,List.mem_reverse,List.mem_range,Nat.lt_succ_iff]

theorem nd : r.ids.Nodup := List.nodup_reverse.mpr List.nodup_range

theorem ids_sum (f : ℕ → ℝ) :
    tot r.ids f = ∑ i ∈ r.ids.toFinset, f i := by
  rw [List.sum_toFinset f r.nd]
  generalize r.ids = a
  induction a with
  | nil => rfl
  | cons i is ih => rw [cons,List.map_cons,List.sum_cons,ih]

/-- Covers arbitrary subsets and either endpoint's first-round map. -/
theorem grouped (pick : Ends v p L → Ends v p L) (f : Ends v p L → ℝ) :
    tot r.ids (fun i => ∑ e ∈ s with r.first (pick e) = i, f e) = ∑ e ∈ s, f e := by
  rw [r.ids_sum]
  exact Finset.sum_fiberwise_of_maps_to
    (fun e _ => List.mem_toFinset.mpr (r.mem_ids.mpr (r.valid (pick e)))) f

theorem sum_mixed (f : Ends v p L → ℝ) :
    tot r.ids (fun i => tot r.ids (fun k => ∑ e ∈ r.mixSet s i k, f e)) =
      ∑ e ∈ s with r.Mixed e, f e := by
  have each (i : ℕ) :
      tot r.ids (fun k => ∑ e ∈ r.mixSet s i k, f e) =
        ∑ e ∈ (s.filter r.Mixed) with r.first e = i, f e := by
    have h := r.grouped ((s.filter r.Mixed).filter (fun e => r.first e = i)) opposite f
    simpa only [mixSet,Finset.filter_filter,and_assoc] using h
  simp_rw [each]
  exact r.grouped (s.filter r.Mixed) id f

theorem partition (f : Ends v p L → ℝ) :
    (∑ e ∈ s, f e) =
      tot r.ids (fun i => ∑ e ∈ r.midSet s i, f e) +
      tot r.ids (fun i => ∑ e ∈ r.sameSet s i, f e) +
      tot r.ids (fun i => tot r.ids (fun k => ∑ e ∈ r.mixSet s i k, f e)) := by
  have a := r.grouped (s.filter r.Medium) id f
  have b := r.grouped (s.filter r.Same) id f
  simp only [Finset.filter_filter,id_eq] at a b
  rw [r.sum_mixed]
  unfold midSet sameSet
  rw [a,b,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rcases r.split e with m|⟨h,eq⟩|⟨h,lt⟩
  · simp [Same,Mixed,m]
  · simp [Same,Mixed,h,eq]
  · simp [Same,Mixed,h,lt,lt.ne]

def medium (i : ℕ) := Zmarks u (r.midSet s i)
def diagonal (i : ℕ) := Zmarks u (r.sameSet s i)
def mixed (i k : ℕ) := Zmarks u (r.mixSet s i k)

theorem covers :
    Zmarks u s = tot r.ids (r.medium s) + tot r.ids (r.diagonal s) +
      tot r.ids (fun i => tot r.ids (r.mixed s i)) :=
  r.partition s (sizeAt u)

theorem mixed_zero {i k : ℕ} (bad : ¬ (i < k ∧ k ≤ r.last)) : r.mixed s i k = 0 :=
  Finset.sum_eq_zero (fun _ he => (bad (r.mix_order s he)).elim)

theorem tables_real :
    ∀ i ∈ r.ids, ∃ k ≤ r.last, ∃ vs,
       r.tables s i = table (bounded u) r.B r.b r.tests k vs :=
  fun i hi => ⟨i,r.mem_ids.mp hi,_,r.realized s i⟩

theorem histories : ∀ k ∈ r.ids, (r.tables s k).History :=
  fun _ hk => r.history s (r.mem_ids.mp hk)

theorem packed {k : ℕ} (hk : k ∈ r.ids) :
    tot r.ids (fun i => AltGrid.Y (r.tables s k) i) ≤
      2^127 * ((r.tables s k).data.g : ℝ)^3 * RealTree.budget p L r.B := by
  have h := r.histories s k hk
  have g := AltGrid.packed h r.ids id (by simpa using r.nd)
  have a := h.allLabels
  rw [← r.budget_eq s k]
  exact g.trans a

/-- The true rank loses at least one logarithmic bin at each step. -/
theorem g_spacing {i k : ℕ} (ik : i ≤ k) (hk : k ≤ r.last) :
    G (r.tests k).T + (k-i) ≤ G (r.tests i).T := by
  induction ik with
  | refl => simp
  | @step k ik ih =>
    have prev := ih (Nat.le_of_succ_le hk)
    have ex := r.run.grid r.last le_rfl []
    have half : (r.tests (k+1)).T = (r.tests k).T / 2 := (ex.round _ hk).2.1
    have ht : 2 ≤ (r.tests k).T := (ex.round _ (Nat.le_of_succ_le hk)).1
    rw [half]
    have h := Data.shrink ht
    omega

theorem order : r.ids.Pairwise (fun i k => (r.tables s i).bin < (r.tables s k).bin) := by
  rw [ids,List.pairwise_reverse]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i k _ hk ik
  have last : k ≤ r.last := Nat.le_of_lt_succ (List.mem_range.mp hk)
  have gap := r.g_spacing ik.le last
  have ht : 2 ≤ (r.tests k).T := ((r.run.grid r.last le_rfl []).round _ last).1
  have pos := Nat.clog_pos (b := 2) (by decide) ht
  simp only [Table.bin,Table.T,min_self,tables,table,Nat.pred_eq_sub_one]
  unfold G at gap
  omega

#print axioms order
#print axioms partition
#print axioms covers
#print axioms mixed_zero
#print axioms tables_real
#print axioms packed
end Plan
end VisitSplit
end
