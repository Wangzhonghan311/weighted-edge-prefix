import AltGrid

/-! Finite sampling with one shared retention decision per prospective label.
The lists of marks may have repetitions. Correlations among their hits
are retained; no multiplication of probabilities of different marks. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds
open scoped Classical
set_option maxHeartbeats 1400000

variable {E M : Type}

/-- Each branch carries its own probability, including branches of mass zero. -/
abbrev Outcome (E : Type) := List E × ℝ

def toss (p : ℝ) : List E → List (Outcome E)
  | [] => [([],1)]
  | e :: L =>
    let t := toss p L
    t.map (fun s => (e :: s.1, p * s.2)) ++
    t.map (fun s => (s.1, (1-p) * s.2))

def mean (p : ℝ) (L : List E) (f : List E → ℝ) :=
  tot (toss p L) (fun s => s.2 * f s.1)

theorem mean_cons (p : ℝ) (e : E) (L : List E) (f : List E → ℝ) :
    mean p (e::L) f = p * mean p L (fun l => f (e::l)) + (1-p) * mean p L f := by
  unfold mean
  rw [toss,total_append,total_map,total_map]
  simp only [mul_assoc,Cross.times]

theorem mean_const (p : ℝ) (L : List E) (c : ℝ) : mean p L (fun _ => c) = c := by
  induction L with
  | nil => simp [mean,toss]
  | cons e L ih => rw [mean_cons,ih]; ring

theorem unit_mass (p : ℝ) (L : List E) : tot (toss p L) Prod.snd = 1 := by
  simpa only [mean,mul_one] using mean_const p L 1

theorem mean_add (p : ℝ) (L : List E) (f g : List E → ℝ) :
    mean p L (fun l => f l + g l) = mean p L f + mean p L g := by
  simp only [mean,mul_add, Cross.plus]

theorem pos {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (L : List E)
    (s : Outcome E) (hs : s ∈ toss p L) : 0 ≤ s.2 := by
  induction L generalizing s with
  | nil => simp [toss] at hs; simp [hs]
  | cons e L ih =>
    rw [toss] at hs
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact mul_nonneg hp (ih _ hr)
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact mul_nonneg (sub_nonneg.mpr hp') (ih _ hr)

theorem sub {p : ℝ} {L : List E} {s : Outcome E}
    (hs : s ∈ toss p L) : s.1.Sublist L := by
  induction L generalizing s with
  | nil => simp [toss] at hs; simp [hs]
  | cons e L ih =>
    rw [toss] at hs
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact (ih hr).cons_cons _
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact (ih hr).cons _

/-- All labels kept, even ones not assigned to a mark. -/
theorem retained (p : ℝ) (L : List E) (w : E → ℝ) :
    mean p L (fun l => tot l w) = p * tot L w := by
  induction L with
  | nil => simp [mean,toss]
  | cons e L ih =>
    rw [mean_cons]
    simp only [Cross.cons]
    rw [mean_add, mean_const, ih]
    ring

def Hit (P : E → Prop) (l : List E) : Prop := ∃ e ∈ l, P e
def count (P : E → Prop) (L : List E) := (L.filter (fun e => decide (P e))).length

theorem miss (p : ℝ) (L : List E) (P : E → Prop) :
    mean p L (fun l => if Hit P l then 0 else 1) = (1-p) ^ count P L := by
  induction L with
  | nil => simp [mean,toss,Hit,count]
  | cons e L ih =>
    rw [mean_cons]
    by_cases pe : P e
    · have yes (l : List E) : Hit P (e :: l) := ⟨e,List.mem_cons_self,pe⟩
      simp only [yes,ite_true,mean_const,ih]
      simp [count,pe,pow_succ,mul_comm]
    · have no (l : List E) : Hit P (e :: l) ↔ Hit P l := by simp [Hit,pe]
      simp only [no,ih]
      have c : count P (e::L) = count P L := by simp [count,pe]
      rw [c]
      ring

theorem chance (p : ℝ) (L : List E) (P : E → Prop) :
    mean p L (fun l => if Hit P l then 1 else 0) = 1 - (1-p) ^ count P L := by
  have eq := mean_add p L (fun l => if Hit P l then 1 else 0)
    (fun l => if Hit P l then 0 else 1)
  have plus (l : List E) :
      (if Hit P l then (1:ℝ) else 0) + (if Hit P l then 0 else 1) = 1 := by
    split <;> simp
  simp only [plus,mean_const,miss] at eq
  exact eq_sub_of_add_eq eq.symm

/-- Rational Bernoulli bound also valid when p = 1. -/
theorem miss_bound {p : ℝ} (hp' : p ≤ 1) (k : ℕ) :
    (1-p)^k * (1 + (k:ℝ)*p) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hp') _)
    nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg p)]

theorem count_le {k : ℕ} {P : E → Prop} {L : List E}
    (f : Fin k → E) (inj : Function.Injective f) (ok : ∀ i, f i ∈ L ∧ P (f i)) :
    k ≤ count P L := by
  let F := L.filter (fun e => decide (P e))
  have hh : Finset.univ.image f ⊆ F.toFinset := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    simp [F,(ok i).1,(ok i).2]
  have h := (Finset.card_le_card hh).trans (List.toFinset_card_le F)
  simp only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at h
  exact h

#print axioms chance
#print axioms miss_bound
#print axioms count_le

theorem rate {U : ℕ} (h : 0 < U) :
    0 ≤ 1/(U:ℝ) ∧ 1/(U:ℝ) ≤ 1 := by
  have hu : (1:ℝ) ≤ U := by exact_mod_cast h
  exact ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ) < U)).mpr (by simpa using hu)⟩

/-- q = 1 handles different rounds and q = 4 the light diagonal. -/
theorem cover {U q : ℕ} (hu : 0 < U) (L : List E) (P : E → Prop)
    (many : U ≤ q * count P L) :
    1 ≤ ((q:ℝ)+1) * mean (1/(U:ℝ)) L (fun l => if Hit P l then 1 else 0) := by
  rw [chance]
  have h := miss_bound (rate hu).2 (count P L)
  have z : (0:ℝ) < U := by exact_mod_cast hu
  have k : (U:ℝ) ≤ q * (count P L:ℝ) := by exact_mod_cast many
  have b : 1 ≤ (q:ℝ) * ((count P L:ℝ) * (1/(U:ℝ))) := by
    rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact (le_div_iff₀ z).mpr (by simpa using k)
  have nn := pow_nonneg (sub_nonneg.mpr (rate hu).2) (count P L)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_left b nn]

#print axioms cover

end RoundSample
end
