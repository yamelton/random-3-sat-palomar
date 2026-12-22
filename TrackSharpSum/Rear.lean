module
public import TrackSharpSum.Roof
import all TrackSharpSum.Roof
public import TrackSharpSum.Verify
import all TrackSharpSum.Verify
public import TrackMidpoint.RearReady
import all TrackMidpoint.RearReady
@[expose] public section


/-! The two suffix arrays use the certified exponential ceilings at
the rear mode and one past the rear mode. Their integer scale incorporates
the square of the original beam normalization. -/
namespace TrackSharpSum
open ThreeSat ThreeSat.Radar TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem ceilings : scan (fun i => Nat.beq (capNum i) (Vnum i)) 42=true := by
  decide +kernel

theorem cap_eq (k : ℕ) (hk : k≤41) : capNum k=Vnum k :=
  Nat.beq_eq.mp (scan_sound _ ceilings (i:=k) (by omega))

private theorem bound (p : Beam) (d : ℕ) (hd : p.key.1+d≤41) :
    eta p^2 * V (p.key.1+d) =
      (fee d (item p):ℝ)/(rearScale:ℝ) := by
  simp only [eta,V,fee,item,cap_eq _ hd,Int.ofNat_eq_coe,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,rearScale,Radar.W,Int.cast_ofNat]
  ring

private theorem bound_zero (p : Beam) (hp : p.key.1 ≤ 40) :
    eta p^2 * V p.key.1 ≤ (fee 0 (item p):ℝ)/(rearScale:ℝ) :=
  (bound p 0 (by omega)).le

private theorem key_bound (i : ℕ) (hi : i<11200) : (beam rearData i).key.1 ≤ 40 := by
  have he : i<rearData.size := by rw [rear_size]; exact hi
  exact (Radar.fits_ok (Radar.fit (of_decide_eq_true passed070) he)).1

private theorem fee_nn (d : ℕ) (x : Item) : 0 ≤ fee d x :=
  mul_nonneg (sq_nonneg x.wt) (Int.natCast_nonneg _)

theorem rear_table : RearTable rearData V (rear 0) (rear 1) := by
  constructor
  · intro j _
    exact ⟨fee_nn 0 _,fee_nn 1 _⟩
  · intro j hj
    exact bound_zero (beam rearData j) (key_bound j hj)
  · intro j hj
    have hh := key_bound j hj
    exact (bound (beam rearData j) 1 (by omega)).le

#print axioms rear_table
end TrackSharpSum


