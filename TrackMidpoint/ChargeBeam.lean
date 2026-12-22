module
public import TrackMidpoint.ChargeNat
import all TrackMidpoint.ChargeNat
@[expose] public section


/-! The numerical comparison is invariant under simultaneous reflection
of the signed frequency and the imaginary coefficients. The same bound
therefore pays for both members of a rear pair. -/
namespace TrackMidpoint.Charge
open ThreeSat ThreeSat.Enclosure ThreeSat.Radar TrackBatch

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

structure Tables (R : Array Box) (T : Array CBox) (h u v : Nat → Nat) : Prop where
  expo : ∀ j < 41, Positive (Radar.get R j) (h j) 32
  phase : ∀ j < 183, Phase (Radar.get T j).re (u j) ∧ Phase (Radar.get T j).im (v j)

def parts (n : Nat) (p : Beam) :=
  (Linear.split n radix p.re, Linear.split n radix p.im)

def billAt (n : Nat) (V : Linear.Big) (R : Array Box) (T : Array CBox) (b : Box) (p : Beam) :=
  charge (Linear.split n radix V) (parts n p) (target R T b p)

private theorem doubleNeg (x : Box) : - - x = x := by
  cases x with
  | mk m e =>
    change Box.mk (- -m) e = _
    rw [Int.neg_neg]

private theorem subZero (x : Box) : x - 0 = x := by
  cases x with
  | mk m e =>
    change Box.mk (m + -(0*D)) (e+0) = _
    simp

private theorem adjusted_reflection (T : Array CBox) (k : Int) :
    adjust T (-1-k) = CBox.mk (adjust T k).re (-(adjust T k).im) := by
  have he : (1+2*(-1-k)).natAbs = (1+2*k).natAbs := by
    rw [show 1+2*(-1-k) = -(1+2*k) by omega,Int.natAbs_neg]
  simp only [adjust,he]
  by_cases hk : 0 ≤ k
  · rw [if_neg (show ¬ 0 ≤ -1-k by omega),if_pos hk]
  · rw [if_pos (show 0 ≤ -1-k by omega),if_neg hk]
    simp only [doubleNeg]

theorem Tables.adjusted {R : Array Box} {T : Array CBox} {h u v : Nat → Nat}
    (ht : Tables R T h u v) (k : Int) (hk : index k < 183) :
    Phase (adjust T k).re (u (index k)) ∧ Phase (adjust T k).im (sign k (v (index k))) := by
  obtain ⟨hr,hi⟩ := ht.phase _ hk
  by_cases hs : 0 ≤ k
  · simp only [adjust,sign,if_pos hs]
    exact ⟨hr,hi⟩
  · simp only [adjust,sign,if_neg hs]
    exact ⟨hr,phaseNeg hi⟩

theorem limits {n : Nat} {p : Beam} (hf : fits n p = true) :
    p.key.1 < 41 ∧ index p.key.2 < 183 ∧ 0 ≤ p.wt ∧ p.wt ≤ 5*W := by
  rw [fits,decide_eq_true_eq] at hf
  obtain ⟨hj,hk,h₁,h₂,_⟩ := hf
  rw [mag,max_le_iff] at hk
  unfold index
  omega

theorem charge_both {n : Nat} {V : Linear.Big} {y : Radix.Data} {b : Box} {B : Nat}
    {R : Array Box} {T : Array CBox} {h u v : Nat → Nat} {p : Beam} {q : PackedBeam}
    (hn : 0 < n) (hu : n ≤ 166) (hy : VectorOK n y V)
    (ht : Tables R T h u v) (hb : Positive b B 2)
    (hr : Agreement n p q) (hf : fits n p = true) :
    billAt n V R T b p ≤ (estimate n y h u v B q : Int) ∧
    billAt n V R T b (mirror p) ≤ (estimate n y h u v B q : Int) := by
  obtain ⟨hj,hk,hlo,hhi⟩ := limits hf
  have hh := ht.expo _ hj
  obtain ⟨hz,hi⟩ := ht.adjusted _ hk
  have hw : (q.wt.toNat:Int) = p.wt := by rw [← hr.wt,Int.toNat_of_nonneg hlo]
  have hc : (q.wt.toNat:Int) ≤ 5*W := hw ▸ hhi
  have a := component_le n _ _ _ _ q.re y hh hz hb hc
  have c := component_le n _ _ _ _ q.im y hh hi (show Positive 0 0 2 by decide) hc
  have d := component_neg n _ _ _ q.im y hh hi hc
  rw [hw] at a c d
  simp only [GoalBox,subZero] at a c d
  have er := prediction_eq hn hu hr.re hy
  have ei := prediction_eq hn hu hr.im hy
  have en := prediction_neg hn hu hr.im hy
  simp only [billAt,charge,parts,target,mirror,reflect,adjusted_reflection,er,ei,en,
    estimate,← hr.key,pairCost,castAdd]
  exact ⟨add_le_add a c, add_le_add a d⟩

end TrackMidpoint.Charge
