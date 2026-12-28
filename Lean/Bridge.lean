import Endpoint
import Lift
open Signing
namespace EdgePrefix
variable {m n : ℕ}
def word (v : Fin n → Edge m) := List.ofFn (fun i => coord (v i))

theorem stepSum (v : Fin n → Edge m) (s : Fin n → Bool) (k : ℕ)
    (hk : k < n) (r : Fin m) :
    block v s 0 (k+1) r = block v s 0 k r +
      sign (s ⟨k,hk⟩) * coord (v ⟨k,hk⟩) r := by
  have diff := blockDiff v s k (k+1) (by omega) r
  have single : block v s k (k+1) r = sign (s ⟨k,hk⟩) * coord (v ⟨k,hk⟩) r := by
    unfold block
    rw [Finset.sum_eq_single (⟨k,hk⟩ : Fin n)]
    · simp [sign]
    · intro t _ hne
      have bad : ¬(k ≤ t.val ∧ t.val < k+1) := by
        intro hh
        exact hne (Fin.ext (by simp; omega))
      simp [bad]
    · simp
  rw [single] at diff
  rw [diff,add_sub_cancel]

theorem fixed (v : Fin n → Edge m) (w : Word (Fin m) ℝ)
    (hw : w.map Prod.fst = word v) :
    ∃ s : Fin n → Bool, ∀ k ≤ n, ∀ r, block v s 0 k r = run (w.take k) (fun _ => 0) r := by
  have len : w.length = n := by simpa [word] using congrArg List.length hw
  let s : Fin n → Bool := fun t => w[t.val]'(by omega) |>.2
  refine ⟨s, ?_⟩
  intro k h r
  induction k with
  | zero => simp [block,run]
  | succ k ih =>
    have hk : k < n := h
    have hwk : k < w.length := by omega
    have hv : w[k].1 = coord (v ⟨k,hk⟩) := by
      have t := congrArg (fun l => l[k]?) hw
      simpa [word,List.getElem?_eq_getElem,hwk,hk] using t
    rw [stepSum v s k hk, ih (by omega), List.take_succ_eq_append_getElem hwk, Signing.append]
    have he : w[k] = (coord (v ⟨k,hk⟩),s ⟨k,hk⟩) := Prod.ext hv rfl
    rw [he]
    rfl

theorem target_of_words
    (h : ∀ (m n : ℕ), 2 ≤ m → 1 ≤ n → ∀ v : Fin n → Edge m,
      Lift.HasSigning ((2:ℝ)^320) (word v)) : Target := by
  apply intervals
  intro m n hm hn v
  obtain ⟨w,hw,good⟩ := h m n hm hn v
  obtain ⟨s,same⟩ := fixed v w hw
  refine ⟨s,?_⟩
  intro k hk r
  rw [same k hk r, abs_le]
  exact good _ _ (List.take_append_drop k w).symm r

def TreeGoal : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 1 ≤ n → ∀ v : Fin n → Edge m,
    Tree ((2:ℝ)^320) (word v) (fun _ => 0)

theorem target_of_trees (h : TreeGoal) : Target := by
  apply target_of_words
  intro m n hm hn v
  obtain ⟨w,hw,good,_⟩ := oneSigning (1/2:ℝ) (by rw [← add_div, one_add_one_eq_two, div_self (by exact two_ne_zero)]) (h m n hm hn v)
  exact ⟨w,hw,good⟩
#print axioms target_of_trees
end EdgePrefix

namespace EdgePrefix
theorem target_of_list_main (p : Lift.Main ((2:ℝ)^320)) : Target := by
  apply target_of_words
  intro m n hm hn v
  have rows : Lift.Rows (List.finRange m) :=
    ⟨List.nodup_finRange _, by simp, ⟨0,by omega⟩, ⟨1,by omega⟩, by simp⟩
  apply p n hn (Fin m) _ rows _ (by simp [word])
  intro f hf
  simp [word] at hf
  obtain ⟨i,rfl⟩ := hf
  refine ⟨(v i).i,(v i).j,(v i).a,(v i).c,(v i).distinct,
    ⟨(v i).ha.1,?_⟩,⟨(v i).hc.1,?_⟩,rfl⟩
  · rw [← mul_two]
    exact (le_div_iff₀ zero_lt_two).mp (v i).ha.2
  · rw [← mul_two]
    exact (le_div_iff₀ zero_lt_two).mp (v i).hc.2

theorem two_sparse_real (p : Lift.Main ((2:ℝ)^320)) (n : ℕ) (hn : 1 ≤ n) :
    Lift.TwoBound n (3 * ((2:ℝ)^320)) :=
  Lift.triple (1/2:ℝ) (by rw [← add_div, one_add_one_eq_two, div_self two_ne_zero]) (p n hn)

#print axioms target_of_list_main
#print axioms two_sparse_real
end EdgePrefix
