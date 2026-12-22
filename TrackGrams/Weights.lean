module
public import TrackGrams.Decay
import all TrackGrams.Decay
public import TrackGrams.Coefficient
import all TrackGrams.Coefficient
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def gCap (n : ℕ) : ℤ :=
  if n<2 then 256 else if n<4 then 8192 else if n<6 then 49152
  else if n<8 then 147456 else 294912

def factor (n : ℕ) : ℤ :=
  if n<2 then 32 else if n<4 then 6 else if n<6 then 3
  else if n<8 then 2 else 1

theorem gCap_data : ∀ i : Fin 17,
    let n : ℕ := i
    (16*(n:ℤ)*n+64*64) ≤ factor n * (64*(n+1:ℤ)*(n+2:ℤ)) ∧
    gCap n * factor n ≤ gCap (n+2) := by
  decide +kernel

theorem gCap_range (n : ℕ) : 1 ≤ gCap n ∧ gCap n ≤ 2^19 := by
  unfold gCap
  split_ifs <;> decide

theorem gRatio_ok (n j : ℕ) : ok (gRatio n j)=true :=
  I.valid_of_contains (I.contains_rat _ _ (by positivity))

theorem gRatio_bound {n j : ℕ} (hn : n < 17) (hj : j ≤ 64) :
    Within (gRatio n j) (factor n * unit) := by
  apply within_rat (by positivity) (by positivity)
  rw [mul_right_comm _ unit]
  apply Int.mul_le_mul_of_nonneg_right _ unitP.le
  exact (add_le_add_right (mul_le_mul (by omega : (j:ℤ) ≤ 64)
    (by omega : (j:ℤ) ≤ 64) (by omega) (by decide)) _).trans (gCap_data ⟨n,hn⟩).1

theorem Data.g_ok (D : Data) {j : ℕ} (hj : j ≤ 512) (n : ℕ) : ok (g n j)=true := by
  induction n using Nat.twoStepInduction with
  | zero => rw [g0]; exact (D.w0_bound hj).1
  | one => rw [g1]; exact (D.w1_bound hj).1
  | more n ih _ =>
    rw [gNext]
    split
    · exact D.pi_recip.1
    · exact ok_mul ih (gRatio_ok _ _)

theorem Data.g_cap (D : Data) {j n : ℕ} (hj : j ≤ 64) (hn : n ≤ 18) :
    Within (g n j) (gCap n * unit) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [g0]; exact D.w0_bound (by omega)
  | one => rw [g1]; exact D.w1_bound (by omega)
  | more n ih _ =>
    rw [gNext]
    split
    · exact D.pi_recip.weaken (le_mul_of_one_le_left unitP.le (gCap_range _).1)
    have hl := gRatio_bound (n:=n) (by omega) hj
    exact ((ih (by omega)).product hl).weaken
      (Int.mul_le_mul_of_nonneg_right (gCap_data ⟨n,by omega⟩).2 unitP.le)

theorem harmonic_cap (h : ℕ) :
    Within (MomentQuadrature.harmonic h) (h*unit) := by
  induction h with
  | zero => simpa [MomentQuadrature.harmonic] using within_zero
  | succ h ih =>
    have step : Within (rat 1 (h+1:ℤ)) unit :=
      within_rat (by omega) (by decide) (by rw [one_mul]; exact le_mul_of_one_le_right unitP.le (by omega))
    rw [MomentQuadrature.harmonic,Nat.cast_succ,add_mul,one_mul]
    exact ih.plus step

def specialWeight (h : ℕ) := neg (divPos (overNat (MomentQuadrature.harmonic h) 16) pi)

theorem Data.special_cap (D : Data) (h : ℕ) :
    Within (specialWeight h) (h*unit) := by
  apply Within.negate
  exact ((harmonic_cap h).over_same (by decide : 0 < 16)).times D.pi_recip le_rfl

def w (n j r : ℕ) := orbitWeight n j (coefficientRow n j 256) r

theorem w_eq {h n j r : ℕ} (hr : orders[r]! = h+1) (hm : h < 256) :
    w n j r = if j=0 && n=0 then specialWeight h else
      mul (overNat (g n j) (if j=0 then 32 else 16)) (scale (aVal n j (h+1)).re (h+1)) := by
  simp only [w,orbitWeight,hr,Nat.add_sub_cancel,
    (aVal_eq n j 256).2 (h+1) (by omega),g,specialWeight,Bool.and_comm]

theorem Data.w_ok (D : Data) {n j r : ℕ} (hj : j ≤ 512) (hr : r < 64) :
    ok (w n j r)=true := by
  have E := (aVal_eq n j 256).2 _ (D.order_max hr)
  unfold w orbitWeight
  dsimp only
  split
  · exact (D.special_cap _).1
  rw [E]
  have k : 0 < (if j=0 then 32 else 16 : ℕ) := by split <;> decide
  exact ok_mul (I.valid_of_contains (I.contains_overNat (lower_ok (D.g_ok hj n)) k))
    (I.valid_of_contains (I.contains_scale (lower_ok (aVal_ok n j _).1) _))

def wb : ℤ := 2^70 * unit

theorem Data.w_bound (D : Data) {n j r : ℕ} (hn : n ≤ 18) (hj : j ≤ 64) (hr : r < 64) :
    Within (w n j r) wb := by
  let h := orders[r]!
  have hm : h ≤ 256 := D.order_max hr
  have E := (aVal_eq n j 256).2 _ hm
  unfold w orbitWeight
  dsimp only
  split
  · exact (D.special_cap _).weaken (Int.mul_le_mul_of_nonneg_right (by omega) unitP.le)
  rw [E]
  have k : 16 ≤ (if j=0 then 32 else 16 : ℕ) := by split <;> decide
  have g' : Within (overNat (g n j) (if j=0 then 32 else 16)) (2^15*unit) := by
    refine (D.g_cap hj hn).over (by omega) ?_
    have : gCap n * unit ≤ 2^19*unit := Int.mul_le_mul_of_nonneg_right (gCap_range n).2 unitP.le
    refine this.trans ?_
    rw [show (2:ℤ)^19 * unit = (2^15*unit)*16 by decide]
    exact mul_le_mul_of_nonneg_left (by omega) (by decide)
  have a' : Within (scale (aVal n j h).re h) (cb*256) :=
    ((aVal_bound hn hj hm).1.nscale h).weaken (mul_le_mul_of_nonneg_left (by omega) (by decide))
  exact g'.times a' (by decide)

end TrackGrams
