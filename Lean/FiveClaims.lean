import SparseMain

/- The release checks below import all headline statements. All intervals
   in the optimization have valid column indices and include singletons. -/
noncomputable section
namespace EdgePrefix
open scoped Classical
variable {m n : ℕ}

theorem treeBound (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (v : Fin n → Edge m) (p : RealTree.Price m n) :
    RealTree.S v p ≤ (2 : ℝ)^320 * RealTree.M p :=
  RealTree.conditional_price RealTree.terminalClosed RealTree.roundClosed m n hm hn v p

theorem prefixBound (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) (v : Fin n → Edge m) :
    ∃ s : Fin n → Bool, ∀ k : ℕ, k ≤ n → ∀ r : Fin m,
      |block v s 0 k r| ≤ (2 : ℝ)^320 := by
  obtain ⟨s,h,_⟩ := main m n hm hn v
  exact ⟨s,h⟩

theorem jointBound (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) (v : Fin n → Edge m) :
    ∃ s : Fin n → Bool,
      (∀ k : ℕ, k ≤ n → ∀ r : Fin m, |block v s 0 k r| ≤ (2 : ℝ)^320) ∧
      (∀ l u : ℕ, l < u → u ≤ n → ∀ r : Fin m, |block v s l u r| ≤ (2 : ℝ)^321) :=
  main m n hm hn v

abbrev Window (m n : ℕ) := {w : Fin (n+1) × Fin (n+1) × Fin m // w.1 < w.2.1}

theorem windowsExist (hm : 2 ≤ m) (hn : 1 ≤ n) : (Finset.univ : Finset (Window m n)).Nonempty :=
  ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩,⟨0,by omega⟩),by change (0 : ℕ) < 1; omega⟩, Finset.mem_univ _⟩

def oneSided (v : Fin n → Edge m) (s : Fin n → Bool) (w : Window m n) : ℝ :=
  block v s w.val.1.val w.val.2.1.val w.val.2.2

def g (v : Fin n → Edge m) (hm : 2 ≤ m) (hn : 1 ≤ n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun s =>
    Finset.univ.sup' (windowsExist hm hn) (oneSided v s)

theorem g_iff (v : Fin n → Edge m) (hm : 2 ≤ m) (hn : 1 ≤ n) (C : ℝ) :
    g v hm hn ≤ C ↔ ∃ s : Fin n → Bool, ∀ l u : ℕ, l < u → u ≤ n →
      ∀ r : Fin m, block v s l u r ≤ C := by
  unfold g
  rw [Finset.inf'_le_iff]
  constructor
  · rintro ⟨s,_,h⟩
    rw [Finset.sup'_le_iff] at h
    refine ⟨s,?_⟩
    intro l u lt hu r
    let w : Window m n := ⟨(⟨l,by omega⟩,⟨u,by omega⟩,r),lt⟩
    exact h w (Finset.mem_univ _)
  · rintro ⟨s,h⟩
    refine ⟨s,Finset.mem_univ _,?_⟩
    rw [Finset.sup'_le_iff]
    intro w _
    exact h _ _ w.property (Nat.le_of_lt_succ w.val.2.1.isLt) _

theorem gapBound (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) (v : Fin n → Edge m) :
    g v hm hn ≤ (2 : ℝ)^321 :=
  (g_iff v hm hn _).mpr (gapMain m n hm hn v)

def uniformGap (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) : ℝ :=
  sInf {C : ℝ | ∀ v : Fin n → Edge m, g v hm hn ≤ C}

theorem uniformBound (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    uniformGap m n hm hn ≤ (2 : ℝ)^321 := by
  let e : Edge m := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro eq
    have q : (0:ℕ) = 1 := congrArg Fin.val eq
    omega,0,0,by norm_num,by norm_num⟩
  apply csInf_le
  · exact ⟨g (fun _ : Fin n => e) hm hn,fun _ h => h (fun _ => e)⟩
  · exact gapBound m n hm hn

theorem sparseBound : ∀ (m n : ℕ) (v : Fin n → Fin m → ℝ),
    (∀ t : Fin n, (Finset.univ.filter (fun r : Fin m => v t r ≠ 0)).card ≤ 2 ∧
      (∑ r : Fin m, |v t r|) ≤ 1) →
    ∃ s : Fin n → Bool, ∀ k : ℕ, k ≤ n → ∀ r : Fin m,
      |∑ t : Fin n, if t.val < k then
        (if s t then (1:ℝ) else -1) * v t r else 0| ≤ 3 * (2:ℝ)^320 := sparseMain

#print axioms treeBound
#print axioms prefixBound
#print axioms jointBound
#print axioms g_iff
#print axioms gapBound
#print axioms uniformBound
#print axioms sparseBound
#print axioms main
#print axioms original
#print axioms gapMain
#print axioms sparseMain
end EdgePrefix
end
