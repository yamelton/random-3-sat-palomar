module
public import TrackBatch.RadixFold
import all TrackBatch.RadixFold
public import SatPrice
import all SatPrice
public import Mathlib.Tactic.NormNum
@[expose] public section


/-! A natural-number implementation of the exact 2893 × 2893 weights.
The last reduction truncates to zero when the rounded charge passes
the unit. No upper bound on the proposed caps is needed for this. -/
namespace TrackBatch.WeightRows
open ThreeSat ThreeSat.Discount ThreeSat.Phase Radix
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

abbrev Caps := Nat → Nat → Nat
def bound : Nat := 2^18

def short (i : Nat) := bif Nat.ble 2880 i then 180 else Nat.mod i 360
def dist (i j : Nat) :=
  let v := Nat.add 1 (Nat.add (short i) (short j))
  Nat.mul 2 (Nat.add (Nat.sub v 360) (Nat.sub 360 v))

def combine (a b : Nat) := Nat.add (Nat.div (Nat.add (Nat.mul 2 a) b) 3) 1
def cheap (x y : Nat) := Nat.sub x (Nat.sub x y)

def fee (f : Caps) (v i j : Nat) :=
  let n := Nat.add (mode i) (mode j)
  let t := dist i j
  let g := f (Nat.add (mode j) (bif Nat.beq (mode i) 0 then 0 else 1)) 0
  bif Nat.ble n 7 && Nat.ble t 160 then
    let b := f n t
    combine b (cheap g (Nat.add (Nat.div (Nat.mul b v) 65536) 1))
  else combine (f n 0) g

def cut (q : Nat) :=
  let d := 65536000
  let v := Nat.mul 282 q
  Nat.div (Nat.mul (Nat.mul 1000 (Nat.sub 65536 q))
    (Nat.add (Nat.add (Nat.mul d d) (Nat.mul d v)) (Nat.mul v v))) (Nat.mul (Nat.mul 718 d) d)

def priceN (f : Caps) (v i j : Nat) := cut (fee f v i j)

theorem short_eq (i : Nat) : (short i : Int) = index i + 180 := by
  unfold short index
  split
  · have h : Nat.ble 2880 i = false := Bool.eq_false_iff.mpr (fun k => by
      have := Nat.le_of_ble_eq_true k
      omega)
    rw [h,cond_false]
    change ((i%360:Nat):Int) = _
    omega
  · rw [Nat.ble_eq_true_of_le (by omega : 2880 ≤ i),cond_true]
    rfl

theorem dist_eq (i j : Nat) : dist i j = (1+index i+index j).natAbs * 2 := by
  change 2 * ((1+(short i+short j)-360) + (360-(1+(short i+short j)))) = _
  have := short_eq i
  have := short_eq j
  omega

theorem cheap_eq (x y : Nat) : (cheap x y : Int) = min (x:Int) (y:Int) := by
  change ((x-(x-y) : Nat) : Int) = _
  omega

private theorem indexCap (i j : Nat) :
    Nat.add (mode j) (bif Nat.beq (mode i) 0 then 0 else 1) =
      mode j + (if mode i=0 then 0 else 1) := by
  by_cases h : mode i = 0
  · rw [h,Nat.beq_refl,cond_true,if_pos rfl]
  · have he : Nat.beq (mode i) 0 = false := Bool.eq_false_iff.mpr (by simpa using h)
    rw [he,cond_false,if_neg h]

private theorem gate (n t : Nat) :
    (Nat.ble n 7 && Nat.ble t 160) = (decide (n < 8) && decide (t ≤ 160)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  omega

theorem fee_eq {T : ExpGrid} {f : Caps} (hc : ∀ j k, read T j k = (f j k:Int))
    {M : Array Int} {v i : Nat} (hv : lookup M i = v) (j : Nat) :
    (fee f v i j : Int) = charge T M i j := by
  simp only [fee,indexCap,dist_eq,gate,charge,hc,hv]
  let n := mode i + mode j
  let t := (1+index i+index j).natAbs * 2
  let g := f (mode j + (if mode i=0 then 0 else 1)) 0
  let test := decide (n < 8) && decide (t ≤ 160)
  change ((bif test then combine (f n t) (cheap g (f n t*v/65536+1)) else combine (f n 0) g : Nat) : Int) =
    if test then blendUp (f n t) (min (g:Int) (((f n t:Int)*v)/unit + 1)) else blendUp (f n 0) g
  cases test
  · rfl
  · change blendUp (f n t) (cheap g (f n t*v/65536+1)) = blendUp (f n t)
      (min (g:Int) (((f n t:Int)*v)/unit + 1))
    rw [cheap_eq]
    rfl

private def extra (q : Nat) :=
  let v := 282*q
  65536000*65536000+65536000*v+v*v

private theorem extra_mono {x y : Nat} (h : x ≤ y) : extra x ≤ extra y := by
  have hv := Nat.mul_le_mul_left 282 h
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _)
    (Nat.mul_le_mul hv hv)

theorem cut_bound (q : Nat) : cut q ≤ bound := by
  change 1000*(65536-q)*extra q / (718*65536000*65536000) ≤ bound
  by_cases h : q ≤ 65536
  · have hc : 1000*65536*extra 65536 / (718*65536000*65536000) ≤ bound :=
      by decide +kernel
    exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (extra_mono h))) hc
  · simp [Nat.sub_eq_zero_of_le (by omega : 65536 ≤ q)]

theorem cut_eq (q : Nat) : (cut q : Int) = reduce q := by
  change ((1000*(65536-q)*extra q / (718*65536000*65536000) : Nat) : Int) =
    max 0 (1000*(65536-(q:Int))*(extra q:Int) / (718*65536000*65536000))
  by_cases h : q ≤ 65536
  · rw [Int.natCast_ediv, Int.natCast_mul, Int.natCast_mul, Int.ofNat_sub h]
    exact (max_eq_right (Int.ediv_nonneg (mul_nonneg
      (mul_nonneg (by decide) (by omega)) (Int.ofNat_zero_le _)) (by decide))).symm
  · have hq : 65536 ≤ q := by omega
    rw [Nat.sub_eq_zero_of_le hq, Nat.mul_zero, Nat.zero_mul, Nat.zero_div]
    symm
    apply max_eq_left
    exact Int.ediv_nonpos_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by decide) (by omega)) (Int.ofNat_zero_le _)) (by decide)

theorem price_eq {T : ExpGrid} {f : Caps} (hc : ∀ j k, read T j k = (f j k:Int))
    {M : Array Int} {v i : Nat} (hv : lookup M i = v) (j : Nat) :
    (priceN f v i j : Int) = price T M i j := by
  rw [priceN, cut_eq, fee_eq hc hv, price]

end TrackBatch.WeightRows
