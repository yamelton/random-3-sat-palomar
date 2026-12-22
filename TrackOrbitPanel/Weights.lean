module
public import TrackOrbitPanel.Bands
import all TrackOrbitPanel.Bands
public import TrackGrams.Matrix
import all TrackGrams.Matrix
public import TrackGrams.PackedProof
import all TrackGrams.PackedProof
@[expose] public section


/-! Access to the verified coefficient rows and exact reconstruction of
the integration weights, including the exceptional harmonic term. -/
namespace OrbitPanel
open SPA SPA.Global SPA.Global.Reference
open TrackGrams (PackedRow aVal g w packedEval)
set_option maxHeartbeats 30000
set_option maxRecDepth 8192

structure Basis where
  q : Scalars
  t : Tables
  gauss : ℕ → Band
  rows : ℕ → ℕ → PackedRow

structure Basis.Exact (b : Basis) : Prop where
  q : b.q.Exact
  t : b.t.Exact
  gauss : Rows.At (gaussTest b.q) 0 513 b.gauss
  rows : ∀ n<19,∀ j<513,packedEval 1 n j 256=b.rows n j

def reAt (p : PackedRow) (h : ℕ) : R :=
  ⟨⟨lane 640 p.ls h,TrackGrams.bias640⟩,⟨lane 640 p.hs h,TrackGrams.bias640⟩⟩

def realAt (p : PackedRow) (h : ℕ) := bif Nat.beq h 0 then R.one else reAt p (Nat.sub h 1)

def imAt (p : PackedRow) : R :=
  ⟨⟨p.il,TrackGrams.bias640⟩,⟨p.ih,TrackGrams.bias640⟩⟩

theorem reAt_eq {b : Basis} (hb : b.Exact) {n j h : ℕ} (hn : n<19) (hj : j<513)
    (hh : h<256) : (reAt (b.rows n j) h).asI=(aVal n j (h+1)).re := by
  rw [← hb.rows n hn j hj]
  obtain ⟨l,u⟩ := TrackGrams.packed_re hn hj hh
  have digit (x k : ℕ) : lane 640 x k=TrackGrams.digit x k := rfl
  have cast : (TrackGrams.bias640:ℤ)=2^639 := by decide
  unfold TrackGrams.loPack at l
  unfold TrackGrams.hiPack at u
  simp only [reAt,R.asI_mk,Z.val_mk,digit,cast,l,u]

theorem realAt_eq {b : Basis} (hb : b.Exact) {n j h : ℕ} (hn : n<19) (hj : j<513)
    (hh : h≤256) : (realAt (b.rows n j) h).asI=(aVal n j h).re := by
  cases h with
  | zero => exact R.asI_one
  | succ h =>
    simp only [realAt,Bool.cond_eq_ite,Nat.beq_eq,Nat.succ_ne_zero,if_false]
    exact reAt_eq hb hn hj hh

theorem imAt_eq {b : Basis} (hb : b.Exact) {n j : ℕ} (hn : n<19) (hj : j<513) :
    (imAt (b.rows n j)).asI=(aVal n j 256).im := by
  rw [← hb.rows n hn j hj]
  obtain ⟨l,u⟩ := TrackGrams.packed_im hn hj
  have cast : (TrackGrams.bias640:ℤ)=2^639 := by decide
  unfold TrackGrams.imLo at l
  unfold TrackGrams.imHi at u
  simp only [imAt,R.asI_mk,Z.val_mk,cast,l,u]

def harmonics (n : ℕ) : R :=
  iter n R.zero fun i t => t.add (ratio 1 (Nat.add i 1))

theorem harmonics_eq (n : ℕ) : (harmonics n).asI=MomentQuadrature.harmonic n := by
  induction n with
  | zero => exact R.asI_zero
  | succ n ih =>
    rw [MomentQuadrature.harmonic,harmonics,iter_succ,R.add_eq,ratio_eq]
    change add (harmonics n).asI (rat 1 (↑(n+1:ℕ))) = _
    rw [ih,Nat.cast_succ]

def weighted (b : Basis) (n j r : ℕ) :=
  let h := b.t.order r
  bif Nat.beq n 0 && Nat.beq j 0 then
    (((harmonics (Nat.sub h 1)).over 16).divP b.q.angle).neg
  else (gaussian b.gauss n j).mul ((realAt (b.rows n j) h).scale h)

theorem weighted_eq {b : Basis} (hb : b.Exact) (D : TrackGrams.Data)
    {n j r : ℕ} (hn : n<19) (hj : j<513) (hr : r<64) :
    (weighted b n j r).asI=w n j r := by
  have e : orders[r]! ≤ 256 := D.order_max hr
  simp only [weighted,w,orbitWeight,Bool.cond_eq_ite,Bool.and_eq_true,Nat.beq_eq,
    decide_eq_true_eq,hb.t.order r hr]
  split
  · rw [R.neg_eq,R.divP_eq,R.over_eq,harmonics_eq,hb.q.angle]
    rfl
  · rw [R.mul_eq,R.scale_eq,gaussian_eq hb.q hb.gauss hn hj,realAt_eq hb hn hj e,
      (TrackGrams.aVal_eq n j 256).2 _ e]
    rfl

end OrbitPanel
