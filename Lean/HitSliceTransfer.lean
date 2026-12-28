import HitSliceParams
import Glue

/-! Raw, uncut hypotheses of Lemma 7 on an actual row allocation.
The source and every residue slice are computed from one common grid. -/
noncomputable section
namespace HitSlice
open EdgePrefix EdgePrefix.RealTree RunInput ClockPath ShiftGeom.Steps MetricGeom
open CutGeom CutGeom.Scene Cross
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable {m n : ℕ} {v : Fin n → Edge m} {p : RealTree.Price m n} {L B : ℝ}
  {X : Fin n → Active p L → ℝ} {u : UnitGroup v p L} {a : Allocation p L B X} {E : Type}

namespace Batch
variable (b : Batch u a E) (k : b.Grid)
local notation "M" => Ends v p L
local notation "R" => Active p L
local notation "G" => b.scene k
local notation "P" => b.motion k
local notation "Z" => b.distances

variable {T : ℕ}
def span (e : E) (t : ℝ) : Prop :=
  ∃ A ∈ b.marks, ∃ C ∈ b.marks, b.uses A = e ∧ b.uses C = e ∧ start A ≤ t ∧ t ≤ start C

def Anchor := ∀ e ∈ b.labels, ∀ C ∈ b.marks, b.span e (start C) →
  b.rowErr (b.owner e) C e ≤ b.H*b.be e

def Frequency := ∀ (l : R) (y t : ℝ),
  tally b.labels (fun e => b.be e = y ∧ b.owner e = l ∧ b.span e t) ≤ limit b.H

def nearby (A : M) := (rows p L).filter fun l =>
  decide (a.error u A l (start A) ≤ 10*b.H*sizeAt u A)

structure Input (T : ℕ) : Prop where
  rank : 2 ≤ T
  scaleH : b.H = GridGeom.D T ^ 2
  nm : b.marks.Nodup
  nl : b.labels.Nodup
  cap : ∀ A ∈ b.marks, sizeAt u A ≤ B
  sep : b.Separated
  valid : ∀ A ∈ b.marks, b.uses A ∈ b.labels
  scale : ∀ A ∈ b.marks, b.be (b.uses A) = sizeAt u A
  used : ∀ e ∈ b.labels, ∃ A ∈ b.marks, b.uses A = e
  fit : b.Fit
  anchor : b.Anchor
  overlap : b.Frequency
  num : ∀ A ∈ b.marks, quota T ≤ Height.countR (b.witnesses A)
  pop : ∀ A ∈ b.marks, Height.countR (b.nearby A) ≤ (T:ℝ)

theorem support {e : E} {j : ℕ} (h : (G).support e j) : b.span e (k.q.read j) := by
  obtain ⟨A,ma,C,mc,ua,uc,lo,hi⟩ := h
  exact ⟨A,ma,C,mc,ua,uc,b.born_before k ma lo,(k.q.mono hi).trans (b.birth_eq k mc).le⟩

theorem overlap (fr : b.Frequency) : (G).overlap (limit b.H) := by
  intro l _ y j
  apply le_trans _ (fr l y (k.q.read j))
  exact tallyMono fun _ _ h => ⟨h.1,h.2.1,b.support k h.2.2⟩

theorem localData (h : b.Input T) : (G).LocalData (ratio T) (b.home T) (Z) := by
  refine ⟨by linarith only [largeQ h.rank],fun A _ => (size_bounds u A).1,?_,h.scale,h.valid,
    b.residue h.scale,?_,?_,?_,?_,?_⟩
  · intro A ma C mc same
    have eq := le_antisymm (b.order k ma mc same.le) (b.order k mc ma same.ge)
    have ac : A.1 = C.1 := Subtype.ext (Fin.ext (Nat.succ.inj eq))
    exact congrArg (scaleAt u) ac
  · intro _ _ l _
    exact Finset.mem_toList.mpr (Finset.mem_univ l)
  · intro e _
    exact Finset.mem_toList.mpr (Finset.mem_univ _)
  · intro A _ l _ e _
    have t := tri (timeAt A) (ballAt u A) (b.price e) ((a.path l).z (start A))
    rw [symN _ (b.price e) _,add_comm] at t
    exact t
  · intro e me C mc sup
    have s := b.support k sup
    rw [b.birth_eq k mc] at s
    exact h.anchor e me C mc s
  · change b.H ≤ 3*width b.H
    unfold width mult
    linarith only [largeH h.rank h.scaleH]

theorem nr : (G).rows.Nodup := Finset.nodup_toList _
theorem nw (A : M) : (b.witnesses A).Nodup :=
  (Finset.nodup_toList _).sublist List.filter_sublist

theorem ball_eq (A : M) : (G).ball A = b.nearby A := by
  classical
  unfold Scene.ball nearby
  apply List.filter_congr
  intro l _
  simp only [decide_eq_decide]
  rfl

def refs (T : ℕ) := refineAt (G) (P) (Z) k.cs k.q.last (ratio T) (quota T) (b.home T)

theorem hits (h : b.Input T) (i : ℕ) :
    (G).FirstHits (ratio T) (P) (quota T) (b.home T) i (Z) (b.refs k T)
      (RadiusGeom.withTails B X) :=
  firstHits (G) (P) (Z) k.cs k.q.last (ratio T) (quota T) (b.home T) i
    (b.localData k h) (b.geometry k h.cap h.sep) (b.windows k) (b.nr k)
    (fun _ _ _ _ => k.q.bound _) (b.length k)

theorem classes (ht : 2 ≤ T) (e : E) : b.home T e ∈ List.range (J T) :=
  List.mem_range.mpr (Nat.mod_lt _ (by have := GridGeom.g3 ht; unfold J; omega))

theorem theta_le : Marks.theta ≤ 1 := by norm_num [Marks.theta]

/-- Lemma 7 itself, via the original Detour.Hidden.transfer. -/
theorem transfer (h : b.Input T) :
    quota T * tot b.marks (sizeAt u) ≤
      2^92 * ((GridGeom.G T:ℝ)*RadiusGeom.withTails B X + quota T * tot b.labels b.be) := by
  obtain ⟨k⟩ := b.grid h.cap
  have big := largeH h.rank h.scaleH
  exact Detour.Hidden.transfer (b.scene k) (b.motion k) (b.delta k)
    (ratio T) (List.range (J T)) (quota T) (b.home T) b.distances (b.refs k T)
    (params h.rank h.scaleH) (b.pathData k big h.fit) (b.directed k) (b.localData k h)
    (b.geometry k h.cap h.sep) (b.projection k h.rank big h.fit)
    Marks.theta_pos theta_le (zero_le_one.trans big) (size big) rfl
    List.nodup_range (b.nr k) h.nm h.nl (fun A _ => b.nw A) h.num
    (fun _ _ _ _ lt => dyadic lt) h.used (fun e _ => b.classes h.rank e)
    (fun A ma => by rw [b.ball_eq k]; exact h.pop A ma)
    (b.overlap k h.overlap) (fun _ => k.q.last) (fun _ _ _ _ => k.q.bound _)
    (b.length k) (classCount T).le (fun i _ => b.hits k h i)

def pieces (T : ℕ) : Rounds.Pieces ℕ ℝ where
  classes := List.range (J T)
  split i := (G).slice (ratio T) (quota T) (b.home T) i (Z) (b.refs k T)
  U := quota T
  r := radius
  T := T
  mult := mult b.H
  F := limit b.H
  Q := ratio T
  length := RadiusGeom.withTails B X

/-- The full Slices object, including the canonical source and links,
for use by the sampling proof. -/
theorem slices (h : b.Input T) {W : ℝ} (len : RadiusGeom.withTails B X ≤ 8*W) :
    ∃ p : Rounds.Pieces ℕ ℝ, Rounds.Slices p (tot b.marks (sizeAt u)) (tot b.labels b.be)
      (GridGeom.G T:ℝ) (1/quota T) W 1 := by
  obtain ⟨k⟩ := b.grid h.cap
  have hp := params h.rank h.scaleH
  have big := largeH h.rank h.scaleH
  have ph : 0 ≤ b.H := zero_le_one.trans big
  have geo := b.geometry k h.cap h.sep
  have proj := b.projection k h.rank big h.fit
  have data := b.localData k h
  have path := b.pathData k big h.fit
  have gap : ∀ A ∈ b.marks, ∀ C ∈ b.marks, sizeAt u A < sizeAt u C →
      2*sizeAt u A ≤ sizeAt u C := fun _ _ _ _ lt => dyadic lt
  obtain ⟨pa,margin⟩ := Detour.Hidden.factor (b.scene k) proj.radius Marks.theta_pos
    theta_le ph hp.mult (size big) (show b.distances.W = 100*mult b.H from rfl)
  have exc := Detour.Hidden.hidden (b.scene k) (b.motion k) (b.delta k)
    geo (b.directed k) proj.radius Marks.theta_pos ph hp.mult (size big) pa margin
    (b.nr k) h.nm (fun A _ => b.nw A) data.witnessRows gap (fun _ => k.q.last)
    (fun _ _ _ _ => k.q.bound _) (b.length k)
  have cuts := (b.scene k).canonicalCuts (ratio T) (List.range (J T)) (b.motion k)
    (quota T) (b.home T) b.distances (b.refs k T) hp geo proj.radius Marks.theta_pos ph
    (size big) List.nodup_range (b.nr k) h.nm h.nl gap h.valid h.scale h.used
    (fun e _ => b.classes h.rank e) (fun A ma => by rw [b.ball_eq k]; exact h.pop A ma)
    (b.overlap k h.overlap) exc
  have pq := zero_lt_one.trans_le hp.u
  refine ⟨b.pieces k T,hp,div_mul_cancel₀ _ pq.ne',⟨by positivity,
    Height.sumPos _ (fun A _ => (size_bounds u A).1.le),?_,?_⟩,
    len.trans_eq (mul_one _).symm,?_,?_,
    (b.scene k).initial (ratio T),(b.scene k).links (ratio T) (quota T) (b.home T)
      b.distances (b.refs k T),rfl,rfl,?_⟩
  · apply Height.sumPos
    intro e me
    obtain ⟨A,ma,rfl⟩ := h.used e me
    exact (size_bounds u A).1.le.trans (h.scale A ma).ge
  · apply le_trans _ (b.length k)
    apply Height.sumPos
    exact fun l _ => sub_nonneg.mpr (geo.mono l 0 k.q.last (Nat.zero_le _))
  · intro i _
    exact (b.scene k).validSlice (ratio T) (b.motion k) (quota T) (b.home T)
      i b.distances (b.refs k T) path data geo proj Marks.theta_pos (b.nr k) h.nm
      (fun A _ => b.nw A) h.num (b.hits k h i)
  · change (Height.countR (List.range (J T)) : ℝ) ≤ _
    exact (classCount T).le
  · change ((b.scene k).initial (ratio T)).Cuts ((b.scene k).links (ratio T) (quota T) (b.home T) b.distances (b.refs k T)) (List.range (J T)) (quota T) (RadiusGeom.withTails B X) (T:ℝ) (mult b.H) (limit b.H) (ratio T)
    exact cuts

#print axioms localData
#print axioms hits
#print axioms transfer
#print axioms slices
end Batch
end HitSlice
