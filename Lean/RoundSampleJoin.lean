import RoundSampleEmpty

/-! The payment object asks for one sample type across all rounds.
An injective change of names preserves every draw, including zero-mass
branches and repeated occurrences. No joint independence is required. -/
noncomputable section
namespace RoundSample
open GridGeom Cross Rounds
set_option maxHeartbeats 1100000

variable {S S' C M T J X I E A : Type}
variable (encode : S → S') (decode : S' → S)

def recode (d : Draw S ℝ) : Draw S' ℝ where
  samples := d.samples.map encode
  prob t := d.prob (decode t)
  z t := d.z (decode t)
  y t := d.y (decode t)

variable (left : Function.LeftInverse decode encode)
include left

theorem recode_mem {d : Draw S ℝ} {t : S'} (h : t ∈ (recode encode decode d).samples) :
    decode t ∈ d.samples := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  rwa [left s]

theorem recode_mass (d : Draw S ℝ) :
    tot (recode encode decode d).samples (recode encode decode d).prob = tot d.samples d.prob := by
  simp only [recode,total_map,left _]

theorem recode_avg (d : Draw S ℝ) (f : S → ℝ) :
    avg (recode encode decode d) (fun t => f (decode t)) = avg d f := by
  simp only [avg,recode,total_map,left _]

theorem off_recode {b : Book I E A ℝ} {i j : I} {W : ℝ}
    {d : Draw S ℝ} {p : S → Pieces C ℝ} (h : OffOK b i j W d p) :
    OffOK b i j W (recode encode decode d) (fun t => p (decode t)) := by
  have M := recode_mass encode decode left d
  have Z := recode_avg encode decode left d d.z
  have Y := recode_avg encode decode left d d.y
  refine ⟨fun _ ht => h.pos _ (recode_mem encode decode left ht),M.trans h.one,
    Z.trans h.caught,?_,Y.trans_le h.used,fun _ ht => h.slices _ (recode_mem encode decode left ht)⟩
  exact h.hit.trans (mul_le_mul_of_nonneg_left Z.symm.le (by norm_num))

omit left in
def changeDiag (a : Diagonal M T J X S C ℝ) : Diagonal M T J X S' C ℝ where
  rs := a.rs
  theta := a.theta
  d := recode encode decode a.d
  p t := a.p (decode t)
  U := a.U
  length := a.length
  heavy := a.heavy
  light := a.light

theorem diag_recode {a : Diagonal M T J X S C ℝ} {inv W g : ℝ}
    (h : DiagOK a inv W g) : DiagOK (changeDiag encode decode a) inv W g := by
  have M := recode_mass encode decode left a.d
  have Z := recode_avg encode decode left a.d a.d.z
  have Y := recode_avg encode decode left a.d a.d.y
  refine ⟨h.u,h.reciprocal,h.theta,h.cert,h.perturb,h.len,h.twice,
    fun _ ht => h.pos _ (recode_mem encode decode left ht),M.trans h.one,
    ?_,Y.trans_le h.used,fun _ ht => h.slices _ (recode_mem encode decode left ht)⟩
  exact h.hit.trans (mul_le_mul_of_nonneg_left Z.symm.le (by norm_num))

#print axioms recode_avg
#print axioms off_recode
#print axioms diag_recode
end RoundSample
end
