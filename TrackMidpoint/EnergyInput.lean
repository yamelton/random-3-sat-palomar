module
public import TrackMidpoint.EnergyMatrix
import all TrackMidpoint.EnergyMatrix
public import Mathlib.Algebra.BigOperators.Intervals
public import TrackMidpoint.Fast
import all TrackMidpoint.Fast
@[expose] public section

/-!
Three extra coordinates account for the real anchor and the two bias
terms of the packed dot product. Check the word and sum bounds directly.
No identity between a proposed sum and the digits is needed.
-/
namespace TrackMidpoint.Energy
open TrackBatch Radix Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def maskOK (n b z : Nat) := Nat.beq (Nat.land z (Lanes.tiles 128 n (2^b-1))) z

theorem mask_spec {n b z : Nat} (hb : b ≤ 128) (h : maskOK n b z = true) :
    z = forward 128 n (Lanes.lane 128 z) ∧ Valid n (2^b) (Lanes.lane 128 z) := by
  have hm (i : Nat) (_ : i < n) : 2^b-1 < base 128 := by
    have hp : (2:Nat)^b ≤ 2^128 := Nat.pow_le_pow_right (by decide) hb
    have : 0 < (2:Nat)^b := by positivity
    unfold base
    omega
  have he : z &&& Lanes.tiles 128 n (2^b-1) = z := Nat.beq_eq.mp h
  rw [Lanes.tiles_eq] at he
  have hz : z < base 128 ^ n := by
    rw [← he]
    exact lt_of_le_of_lt Nat.and_le_right (Lanes.forward_lt (f:=fun _ => 2^b-1) hm)
  refine ⟨Lanes.rebuild hz,fun i hi => ?_⟩
  have ht := Lanes.lane_forward (f:=fun _ => 2^b-1) hm i hi
  rw [← he]
  change ((z &&& _) >>> (128*i)) &&& (2^128-1) ≤ _
  rw [Nat.shiftRight_and_distrib,Nat.and_assoc]
  exact le_trans Nat.and_le_right (ht.le.trans (Nat.sub_le _ _))

def rowOK (n : Nat) (x : Data) := maskOK n 49 x.word && Nat.ble x.total (2^56)

def inputOK (n : Nat) (y : Data) (b : Nat) :=
  maskOK n 64 y.word && Nat.ble y.total (2^71) && Nat.ble b (2^261)

def rev (n : Nat) (y : Data) (i : Nat) := Lanes.lane 128 y.word (n-1-i)

theorem rev_spec {n b : Nat} {y : Data} (h : inputOK n y b = true) :
    y.word = backward 128 n (rev n y) ∧ Valid n (2^64) (rev n y) := by
  have hm := mask_spec (by decide : 64 ≤ 128) (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1
  refine ⟨hm.1.trans ?_,fun i hi => hm.2 _ (by omega)⟩
  unfold forward backward rev
  exact (sum_range_reflect (fun i => Lanes.lane 128 y.word i * base 128 ^ i) n).symm

def extend (n : Nat) (f : Vec) (a b c i : Nat) :=
  bif Nat.blt i n then f i else bif Nat.beq i n then a else
    bif Nat.beq i (n+1) then b else c

def row (n : Nat) (x : Data) (w : Nat) :=
  extend n (Lanes.lane 128 x.word) (16*w) (2^47) x.total

def plus (n : Nat) (y : Data) (b : Nat) :=
  extend n (rev n y) (b >>> 210) (n*2^62) 0

def minus (n : Nat) (y : Data) :=
  extend n (fun _ => 0) 0 y.total (2^62)

theorem extended {n d : Nat} {f : Vec} {a b c : Nat} (h : Valid n d f)
    (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) : Valid (n+3) d (extend n f a b c) := by
  intro i _
  unfold extend
  cases e : Nat.blt i n
  · cases Nat.beq i n <;> cases Nat.beq i (n+1) <;> first | exact ha | exact hb | exact hc
  · exact h i (Nat.blt_eq.mp e)

theorem row_valid {n w : Nat} {x : Data} (hw : w ≤ 2^46) (h : rowOK n x = true) :
    Valid (n+3) (2^56) (row n x w) := by
  obtain ⟨hz,ht⟩ := Bool.and_eq_true_iff.mp h
  have hf := (mask_spec (by decide : 49 ≤ 128) hz).2
  exact extended (fun i hi => le_trans (hf i hi) (by decide)) (by omega) (by decide)
    (Nat.ble_eq.mp ht)

theorem input_valid {n b : Nat} {y : Data} (hn : n ≤ 166) (h : inputOK n y b = true) :
    Valid (n+3) (2^71) (plus n y b) ∧ Valid (n+3) (2^71) (minus n y) := by
  have hy := (rev_spec h).2
  simp only [inputOK,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨extended (fun i hi => le_trans (hy i hi) (by decide))
    (by rw [Nat.shiftRight_eq_div_pow]; omega) (by omega) (by decide),
    extended (fun _ _ => Nat.zero_le _) (by decide) h.1.2 (by decide)⟩

theorem dot_extend (n : Nat) (f g : Vec) (a b c p q r : Nat) :
    dot (n+3) (extend n f a b c) (extend n g p q r) =
    dot n f g + a*p + b*q + c*r := by
  unfold dot extend
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  have low {x : Nat} (h : x < n) : Nat.blt x n = true := Nat.blt_eq.mpr h
  have high {x : Nat} (h : n ≤ x) : Nat.blt x n = false :=
    Bool.eq_false_iff.mpr fun h' => (Nat.not_lt_of_ge h) (Nat.blt_eq.mp h')
  have d {x y : Nat} (h : y < x) : Nat.beq x y = false :=
    Bool.eq_false_iff.mpr fun h' => (Nat.ne_of_gt h) (Nat.beq_eq.mp h')
  simp only [high (show n ≤ n by omega), high (show n ≤ n+1 by omega),
    high (show n ≤ n+2 by omega),d (show n < n+1 by omega),d (show n < n+2 by omega),
    d (show n+1 < n+2 by omega),Nat.beq_refl,Bool.cond_false,Bool.cond_true]
  congr 3
  exact sum_congr rfl fun i hi => by rw [low (mem_range.mp hi)]; rfl

def score (n : Nat) (y : Data) (b : Nat) (z : Vec) :=
  (dot (n+3) z (plus n y b) : Int) - dot (n+3) z (minus n y)

theorem score_eq {n b : Nat} {x y : Data} (hp : 0 < n) (hn : n ≤ 166)
    (hx : rowOK n x = true) (hy : inputOK n y b = true) (w : Nat) :
    score n y b (row n x w) =
    inner 128 n (2^47) (2^62) x y + 16*(w:Int)*(↑(b >>> 210) : Int) := by
  have ha := mask_spec (by decide : 49 ≤ 128) (Bool.and_eq_true_iff.mp hx).1
  have hb := rev_spec hy
  have he : raw 128 n x.word y.word = dot n (Lanes.lane 128 x.word) (rev n y) := by
    exact (congrArg₂ (raw 128 n) ha.1 hb.1).trans <| raw_eq hp
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)) (by decide)) ha.2 hb.2
  rw [score,row,plus,minus,dot_extend,dot_extend,inner,pos,neg,he]
  have hz : dot n (Lanes.lane 128 x.word) (fun _ => 0) = 0 := by simp [dot]
  rw [hz]
  simp only [show ∀ a b, Nat.add a b = a+b from fun _ _ => rfl,
    show ∀ a b, Nat.mul a b = a*b from fun _ _ => rfl]
  push_cast
  ring

#print axioms score_eq
end TrackMidpoint.Energy
