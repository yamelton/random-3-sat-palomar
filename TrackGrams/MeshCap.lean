module
public import TrackGrams.Arithmetic
import all TrackGrams.Arithmetic
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def meshFactor (m h n : ℕ) : ℤ := ((8*m*h:ℕ) : ℤ) - ↑(4*m*n:ℕ)
def meshDen (m h : ℕ) := 8*m + 8*m*h

def meshNext (m n j h : ℕ) (x : PairI) : PairI :=
  let b := meshFactor m h n
  let d := meshDen m h
  ⟨overNat (add (signedScale x.re b) (scale x.im j)) d,
   overNat (sub (signedScale x.im b) (scale x.re j)) d⟩

def meshValue (m n j : ℕ) : ℕ → PairI
  | 0 => ⟨one,zero⟩
  | h+1 => meshNext m n j h (meshValue m n j h)

/-- A positive majorant for the real and imaginary parts. The integer
    coefficients absorb the outward rounding of both signs. -/
def meshBoundFactor (h : ℕ) := max (8*h) (72-8*h) + 512

def meshBound : ℕ → ℕ
  | 0 => 1
  | h+1 => (meshBound h * meshBoundFactor h + (8*(h+1)-1))/(8*(h+1))

theorem meshBound_next (h : ℕ) :
    meshBound h * meshBoundFactor h ≤ meshBound (h+1) * (8*(h+1)) := by
  rw [meshBound]
  let d := 8*(h+1)
  let a := meshBound h * meshBoundFactor h
  change a ≤ ((a+(d-1))/d)*d
  rw [Nat.mul_comm]
  have z := Nat.div_add_mod (a+(d-1)) d
  have t := Nat.mod_lt (a+(d-1)) (by omega : 0 < d)
  omega

theorem meshBound_mono : Monotone meshBound := by
  apply monotone_nat_of_le_succ
  intro h
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 8*(h+1))
  exact (Nat.mul_le_mul_left _ (by unfold meshBoundFactor; omega : 8*(h+1) ≤ meshBoundFactor h)).trans
    (meshBound_next h)

theorem meshBound_max {h : ℕ} (hm : h ≤ 256) : meshBound h ≤ 2^226 := by
  apply (meshBound_mono hm).trans
  decide +kernel

structure MeshDomain (m n j : ℕ) : Prop where
  positive : 0 < m
  mode : n ≤ 18
  index : j ≤ 512*m

theorem MeshDomain.factor {m n j : ℕ} (D : MeshDomain m n j) (h : ℕ) :
    |meshFactor m h n| + j ≤ (meshBoundFactor h:ℤ)*m := by
  have hm := D.positive
  have hn := D.mode
  have hj : (j:ℤ) ≤ 512*m := by exact_mod_cast D.index
  have E : meshFactor m h n = (8*h-4*n:ℤ)*m := by
    simp only [meshFactor,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have K : |(8*h:ℤ)-4*n| + 512 ≤ (meshBoundFactor h:ℤ) := by
    unfold meshBoundFactor
    rw [← le_sub_iff_add_le,abs_le]
    omega
  rw [E,abs_mul,abs_of_nonneg (by omega : (0:ℤ) ≤ m)]
  have H := Int.mul_le_mul_of_nonneg_right K (by omega : (0:ℤ) ≤ m)
  rw [add_mul] at H
  exact (add_le_add le_rfl hj).trans H

theorem MeshDomain.den {m n j : ℕ} (D : MeshDomain m n j) (h : ℕ) : 0 < meshDen m h :=
  Nat.add_pos_left (Nat.mul_pos (by decide) D.positive) _

def meshCap (h : ℕ) := (meshBound h:ℤ)*unit

theorem MeshDomain.cap_step {m n j : ℕ} (D : MeshDomain m n j) (h : ℕ) :
    meshCap h * |meshFactor m h n| + meshCap h * j ≤ meshCap (h+1) * meshDen m h := by
  rw [← mul_add]
  have hn : 0 ≤ meshCap h := mul_nonneg (by omega) unitP.le
  have B := Int.mul_le_mul_of_nonneg_left (D.factor h) hn
  refine B.trans ?_
  have X := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right (by exact_mod_cast meshBound_next h :
      (meshBound h:ℤ) * meshBoundFactor h ≤ (meshBound (h+1):ℤ) * (8*(h+1:ℤ))) unitP.le)
    (by omega : (0:ℤ) ≤ m)
  simp only [meshCap,meshDen,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have rearrange (a b c t r s : ℤ)
      (K : a*b*t*r ≤ c*(8*(s+1))*t*r) : a*t*(b*r) ≤ c*t*(8*r+8*r*s) := by
    calc
      _ = a*b*t*r := by ring
      _ ≤ c*(8*(s+1))*t*r := K
      _ = _ := by ring
  exact rearrange _ _ _ _ _ _ X

theorem MeshDomain.value_cap {m n j : ℕ} (D : MeshDomain m n j) (h : ℕ) :
    Within (meshValue m n j h).re (meshCap h) ∧ Within (meshValue m n j h).im (meshCap h) := by
  induction h with
  | zero =>
    simp only [meshValue,meshCap,meshBound,Nat.cast_one,one_mul]
    exact ⟨within_one,within_zero.weaken unitP.le⟩
  | succ h ih =>
    let b := meshFactor m h n
    exact ⟨((ih.1.zscale b).plus (ih.2.nscale j)).over (D.den h) (D.cap_step h),
      ((ih.2.zscale b).minus (ih.1.nscale j)).over (D.den h) (D.cap_step h)⟩

theorem meshCap_small {h : ℕ} (hm : h ≤ 256) : meshCap h < 2^639 := by
  have H : meshCap h ≤ 2^226*unit :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast meshBound_max hm) unitP.le
  exact H.trans_lt (by decide)

end TrackGrams
