module
public import TrackBatch.Lanes
import all TrackBatch.Lanes
public import TrackBatch.SliceCheck
import all TrackBatch.SliceCheck
@[expose] public section


/-! All ordered products for one source order are formed in parallel.
Padded weights have independent 576-bit lanes. The first fixed-point
division is a masked shift after one scalar multiplication. -/
namespace TrackBatch.Wide
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch Radix Lanes
open Columns Slices

set_option exponentiation.threshold 1024
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def W : Nat := 576

structure Ext where
  r : Columns.Row
  y : Nat

def Good (a c : Bool) (p : Weights.Key) (e : Ext) :=
  Stored a p e.r ∧ e.y = forward W (orders a) (Columns.digit (e.r.y c))

def expanded (a c : Bool) (r : Columns.Row) :=
  (chunks false W (Columns.digit (r.y c)) 7 (orders a) 0).word

theorem expanded_eq (a c : Bool) (r : Columns.Row) :
    expanded a c r = forward W (orders a) (Columns.digit (r.y c)) := by
  have hn : orders a < 2^7 := by cases a <;> decide
  rw [expanded,chunks_eq _ _ _ _ _ _ hn]
  simp only [Nat.zero_add]
  rfl

def wideProd (k u v : Nat) :=
  let plus := Nat.add (Nat.mul u v)
    (Nat.mul (Nat.mul 2 (Nat.mul xLimit yLimit)) (tiles W k 1))
  let minus := Nat.add (Nat.mul (Nat.mul yLimit u) (tiles W k 1)) (Nat.mul xLimit v)
  pick W k 260 276 (Nat.sub plus minus)

private theorem bounded_product {u v X Y : Nat} (hu : u ≤ 2*X) (hv : v ≤ 2*Y) :
    Y*u + X*v ≤ u*v + 2*(X*Y) ∧ u*v + 2*(X*Y) - (Y*u+X*v) ≤ 2*(X*Y) := by
  have hb : (0:Int) ≤ ((u:Int)-X)*((v:Int)-Y) + (X:Int)*Y ∧
      ((u:Int)-X)*((v:Int)-Y) + (X:Int)*Y ≤ 2*((X:Int)*Y) := by
    have hu' : |(u:Int)-X| ≤ (X:Int) := by rw [abs_le]; omega
    have hv' : |(v:Int)-Y| ≤ (Y:Int) := by rw [abs_le]; omega
    have hp := mul_le_mul hu' hv' (abs_nonneg _) (Int.ofNat_zero_le _)
    rw [← abs_mul,abs_le] at hp
    omega
  have he : (((u*v+2*(X*Y):Nat):Int)) - ((Y*u+X*v:Nat):Int) =
      ((u:Int)-X)*((v:Int)-Y) + (X:Int)*Y := by push_cast; ring
  omega

theorem wideProd_eq (k u : Nat) (f : Nat → Nat) (hu : u ≤ 2*xLimit)
    (hv : ∀ i < k, f i ≤ 2*yLimit) :
    wideProd k u (forward W k f) =
      forward W k (fun i => product xLimit yLimit u (f i)) := by
  let X := xLimit
  let Y := yLimit
  let q := fun i => u*f i + 2*(X*Y) - (Y*u+X*(f i))
  have hi (i : Nat) (h : i < k) := bounded_product hu (hv i h)
  have he : u * forward W k f + 2*(X*Y) * tiles W k 1 -
      (Y*u * tiles W k 1 + X * forward W k f) = forward W k q := by
    rw [tiles_eq,Lanes.mul,Lanes.mul,Lanes.mul,Lanes.mul,Lanes.add,Lanes.add]
    simp only [Nat.mul_one]
    exact Lanes.sub _ _ _ _ fun i h => (hi i h).1
  have hq (i : Nat) (h : i < k) : q i < base W :=
    lt_of_le_of_lt (hi i h).2 (by decide +kernel)
  change pick W k 260 276 (u * forward W k f + 2*(X*Y) * tiles W k 1 -
      (Y*u * tiles W k 1 + X * forward W k f)) = _
  rw [he,pick_eq (by decide) hq]
  apply forward_congr
  intro i h
  have hb : q i >>> 260 < 2^276 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
    exact lt_of_le_of_lt (hi i h).2 (by decide +kernel)
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb]
  rfl

def packedPiece (k : Nat) (b : Bool) (m : Nat) (e : Ext) :=
  wideProd k (Columns.digit (e.r.x b) m) e.y

private theorem digit_bound {L E : Nat} {z : Box} {u : Nat} (h : Correct L E z u) :
    u ≤ 2*L := by
  obtain ⟨_,h₁,_,_,h₂⟩ := h
  omega

theorem packedPiece_eq {a c : Bool} (b : Bool) {m : Nat} (hm : m < orders a)
    {p : Weights.Key} {e : Ext} (h : Good a c p e) :
    packedPiece (orders a) b m e =
      forward W (orders a) (fun n => piece b c m n e.r) := by
  have hu := digit_bound (h.1 m hm b).1
  have hv (i : Nat) (hi : i < orders a) := digit_bound (h.1 i hi c).2
  rw [packedPiece,h.2,wideProd_eq _ _ _ hu hv]
  rfl

theorem piece_bound {a c : Bool} (b : Bool) {m n : Nat} (hm : m < orders a)
    (hn : n < orders a) {p : Weights.Key} {e : Ext} (h : Good a c p e) :
    piece b c m n e.r ≤ 2^275 := by
  have hu := digit_bound (h.1 m hm b).1
  have hv := digit_bound (h.1 n hn c).2
  change ((Columns.digit (e.r.x b) m * Columns.digit (e.r.y c) n +
      2*(xLimit*yLimit) - (yLimit*Columns.digit (e.r.x b) m +
      xLimit*Columns.digit (e.r.y c) n)) >>> 260) ≤ 2^275
  rw [Nat.shiftRight_eq_div_pow]
  exact le_trans (Nat.div_le_div_right (bounded_product hu hv).2) (by decide +kernel)

end TrackBatch.Wide
