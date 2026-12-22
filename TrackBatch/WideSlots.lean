module
public import TrackBatch.WideProduct
import all TrackBatch.WideProduct
@[expose] public section


namespace TrackBatch.Wide
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch Radix Lanes
open Columns Slices

set_option exponentiation.threshold 1024
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

noncomputable def pieceWords (k : Nat) (b : Bool) (m : Nat) (es : List Ext) :=
  List.rec (motive:=fun _ => Nat) 0 (fun e _ z => Nat.add (packedPiece k b m e) z) es

theorem pieceWords_eq {a c : Bool} (b : Bool) {m : Nat} (hm : m < orders a)
    {ps : List Weights.Key} {es : List Ext} (h : List.Forall₂ (Good a c) ps es) :
    pieceWords (orders a) b m es = forward W (orders a)
      (fun n => pieceSum b c m n (es.map Ext.r)) := by
  induction h with
  | nil =>
    change 0 = forward W (orders a) (fun _ => 0)
    simp [forward]
  | @cons p e ps es he _ ih =>
    change packedPiece (orders a) b m e + pieceWords (orders a) b m es = _
    rw [packedPiece_eq b hm he,ih,Lanes.add]
    rfl

theorem sum_bound {a c : Bool} (b : Bool) {m n : Nat} (hm : m < orders a)
    (hn : n < orders a) {ps : List Weights.Key} {es : List Ext}
    (h : List.Forall₂ (Good a c) ps es) :
    pieceSum b c m n (es.map Ext.r) ≤ 2^275*es.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons p e ps es he _ ih =>
    change piece b c m n e.r + pieceSum b c m n (es.map Ext.r) ≤ _
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (piece_bound b hm hn he)

def big : Nat := 2^72
def height : Nat := (big + bias)*divisor

def shifted (v len : Nat) := (v + height - coeff*len) >>> 215

def centerWords (k v len : Nat) :=
  pick W k 215 76
    (Nat.sub (Nat.add v (Nat.mul height (tiles W k 1)))
      (Nat.mul (Nat.mul coeff len) (tiles W k 1)))

noncomputable def allSlots (k : Nat) (b : Bool) (m : Nat) (es : List Ext) :=
  centerWords k (pieceWords k b m es) es.length

private theorem centered_bounds {v len : Nat} (hl : len ≤ 360) (hv : v ≤ 2^275*len) :
    coeff*len ≤ v + height ∧ v + height - coeff*len < 2^290 := by
  have hc : coeff*len ≤ height := le_trans
    (Nat.mul_le_mul_left _ hl) (by decide +kernel)
  have he : v + height < 2^290 := lt_of_le_of_lt (Nat.add_le_add_right
    (le_trans hv (Nat.mul_le_mul_left _ hl)) _) (by decide +kernel)
  omega

theorem shifted_bound {v len : Nat} (hl : len ≤ 360) (hv : v ≤ 2^275*len) :
    shifted v len < 2^76 := by
  rw [shifted,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
  exact lt_trans (centered_bounds hl hv).2 (by decide +kernel)

theorem shifted_slot (b c : Bool) (m n : Nat) (es : List Ext) :
    shifted (pieceSum b c m n (es.map Ext.r)) es.length - big =
      slot b c m n (es.map Ext.r) := by
  let v := pieceSum b c m n (es.map Ext.r)
  change shifted v es.length - big =
    (v + bias*divisor - coeff*(es.map Ext.r).length) >>> 215
  rw [List.length_map,shifted,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  have hh : height = big * divisor + bias * divisor := Nat.add_mul _ _ _
  rw [hh]
  change ((v + (big*divisor + bias*divisor) - coeff*es.length)/divisor - big) =
    (v+bias*divisor-coeff*es.length)/divisor
  rw [show v+(big*divisor+bias*divisor) = v+bias*divisor+big*divisor by omega]
  by_cases h : coeff*es.length ≤ v+bias*divisor
  · rw [show v+bias*divisor+big*divisor-coeff*es.length =
          v+bias*divisor-coeff*es.length+big*divisor by omega, Nat.add_mul_div_right _ _
      (by decide +kernel : 0 < divisor),Nat.add_sub_cancel]
  · have hh' : (v+bias*divisor+big*divisor-coeff*es.length)/divisor ≤ big := by
      exact le_trans (Nat.div_le_div_right (by omega : v+bias*divisor+big*divisor-coeff*es.length ≤ big*divisor))
        (by rw [Nat.mul_div_cancel _ (by decide +kernel : 0 < divisor)])
    rw [Nat.sub_eq_zero_of_le hh',Nat.sub_eq_zero_of_le (by omega : v+bias*divisor ≤ coeff*es.length),
        Nat.zero_div]

theorem centerWords_eq (k len : Nat) (f : Nat → Nat) (hl : len ≤ 360)
    (hf : ∀ i < k, f i ≤ 2^275*len) :
    centerWords k (forward W k f) len =
      forward W k (fun i => shifted (f i) len) := by
  let q := fun i => f i + height - coeff*len
  have hq (i : Nat) (hi : i < k) := centered_bounds hl (hf i hi)
  have he : forward W k f + height * tiles W k 1 - coeff*len * tiles W k 1 =
      forward W k q := by
    rw [tiles_eq,Lanes.mul,Lanes.mul,Lanes.add]
    simp only [Nat.mul_one]
    exact Lanes.sub _ _ _ _ fun i hi => (hq i hi).1
  change pick W k 215 76 (forward W k f + height * tiles W k 1 -
    coeff*len * tiles W k 1) = _
  have hb (i : Nat) (hi : i < k) : q i < base W :=
    lt_trans (hq i hi).2 (by decide +kernel)
  rw [he,pick_eq (by decide) hb]
  apply forward_congr
  intro i hi
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (shifted_bound hl (hf i hi))

def value (w n : Nat) := Nat.sub (lane W w n) big

theorem allSlots_eq {a c : Bool} (b : Bool) {m n : Nat} (hm : m < orders a)
    (hn : n < orders a) {ps : List Weights.Key} {es : List Ext}
    (hl : ps.length ≤ 360) (h : List.Forall₂ (Good a c) ps es) :
    value (allSlots (orders a) b m es) n = slot b c m n (es.map Ext.r) := by
  have ht := h.length_eq
  have hz : es.length ≤ 360 := by omega
  have he (i : Nat) (hi : i < orders a) := sum_bound b hm hi h
  have hb (i : Nat) (hi : i < orders a) :
      shifted (pieceSum b c m i (es.map Ext.r)) es.length < base W :=
    lt_trans (shifted_bound hz (he i hi)) (by decide +kernel)
  rw [value,allSlots,pieceWords_eq b hm h,centerWords_eq _ _ _ hz he,
    lane_forward hb n hn]
  exact shifted_slot _ _ _ _ _

end TrackBatch.Wide
