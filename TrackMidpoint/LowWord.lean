module
public import TrackMidpoint.Tiles
import all TrackMidpoint.Tiles
@[expose] public section


/-! Two signed 64-bit coefficients act on 166 signed matrix entries.
We append two unused positions to make 21 groups of eight. Each slot
contains the exact biased quotient from ThreeSat.Cascade.weighted. -/
namespace TrackMidpoint.LowWord
open TrackBatch Radix TrackPower.Dense
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def pos (c d x y : Nat) := c*x + d*y + 2^112

def neg (c d x y : Nat) := 2^63*(x+y) + 2^47*(c+d)

def pre (c d x y : Nat) := pos c d x y - neg c d x y

def cell (c d x y : Nat) := pre c d x y / 2^46

theorem mul_bound {c x : Nat} (hc : c < 2^64) (hx : x ≤ 2^48) :
    -(2^110) ≤ ((c:Int)-2^63)*((x:Int)-2^47) ∧
    ((c:Int)-2^63)*((x:Int)-2^47) ≤ 2^110 := by
  have ha : |(c:Int)-2^63| ≤ 2^63 := by rw [abs_le]; omega
  have hb : |(x:Int)-2^47| ≤ 2^47 := by rw [abs_le]; omega
  rw [← abs_le,abs_mul,show (2^110:Int) = 2^63 * 2^47 by decide]
  exact mul_le_mul ha hb (abs_nonneg _) (by decide)

theorem pre_ok {c d x y : Nat} (hc : c < 2^64) (hd : d < 2^64)
    (hx : x ≤ 2^48) (hy : y ≤ 2^48) :
    neg c d x y ≤ pos c d x y ∧ pre c d x y ≤ 2^112 ∧
    (pre c d x y:Int) =
      ((c:Int)-2^63)*((x:Int)-2^47) + ((d:Int)-2^63)*((y:Int)-2^47) + 2^111 := by
  have he : (pos c d x y:Int) - neg c d x y =
      ((c:Int)-2^63)*((x:Int)-2^47) + ((d:Int)-2^63)*((y:Int)-2^47) + 2^111 := by
    unfold pos neg
    push_cast
    ring
  have h₁ := mul_bound hc hx
  have h₂ := mul_bound hd hy
  unfold pre
  omega

theorem cell_ok {c d x y : Nat} (hc : c < 2^64) (hd : d < 2^64)
    (hx : x ≤ 2^48) (hy : y ≤ 2^48) :
    cell c d x y ≤ 2^66 ∧ (cell c d x y:Int) =
      (((c:Int)-2^63)*((x:Int)-2^47) + ((d:Int)-2^63)*((y:Int)-2^47)) / 2^46 + 2^65 := by
  obtain ⟨_,hu,he⟩ := pre_ok hc hd hx hy
  unfold cell
  constructor
  · exact le_trans (Nat.div_le_div_right hu) (by decide)
  · rw [Int.natCast_ediv,he,Nat.cast_pow,Nat.cast_ofNat,
      show (2^111:Int) = 2^65*2^46 by decide,Int.add_mul_ediv_right _ _ (by decide)]

def prepare (n c d x y : Nat) :=
  let v := Lanes.ones 128 n
  let p := Nat.add (Nat.add (Nat.mul c x) (Nat.mul d y)) (Nat.shiftLeft v 112)
  let q := Nat.add (Nat.shiftLeft (Nat.add x y) 63)
    (Nat.mul (Nat.shiftLeft (Nat.add c d) 47) v)
  Nat.sub p q

def apply (c d x y : Nat) := Lanes.divide 168 (prepare 168 c d x y)

theorem prepare_eq {n c d : Nat} {f g : Nat → Nat}
    (hc : c < 2^64) (hd : d < 2^64)
    (hf : ∀ i < n, f i ≤ 2^48) (hg : ∀ i < n, g i ≤ 2^48) :
    prepare n c d (forward 128 n f) (forward 128 n g) =
      forward 128 n (fun i => pre c d (f i) (g i)) := by
  let x := forward 128 n f
  let y := forward 128 n g
  let v := Lanes.ones 128 n
  have hp : c*x + d*y + (v <<< 112) = forward 128 n (fun i => pos c d (f i) (g i)) := by
    unfold v x y
    rw [Lanes.ones_eq (by decide),Nat.shiftLeft_eq,Nat.mul_comm _ (2^112:Nat)]
    simp only [Lanes.scale,Lanes.add,Nat.mul_one,pos]
  have hq : ((x+y) <<< 63) + (((c+d) <<< 47)*v) =
      forward 128 n (fun i => neg c d (f i) (g i)) := by
    unfold v x y
    rw [Lanes.ones_eq (by decide),Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      Nat.mul_comm _ (2^63:Nat),Nat.mul_comm _ (2^47:Nat)]
    simp only [Lanes.add,Lanes.scale,Nat.mul_one,neg]
  change c*x + d*y + (v <<< 112) - (((x+y) <<< 63) + (((c+d) <<< 47)*v)) = _
  rw [hp,hq]
  apply Nat.sub_eq_of_eq_add
  rw [Lanes.add]
  exact Lanes.congr _ _ fun i hi =>
    (Nat.sub_add_cancel (pre_ok hc hd (hf i hi) (hg i hi)).1).symm

theorem apply_eq {c d : Nat} {f g : Nat → Nat} (hc : c < 2^64) (hd : d < 2^64)
    (hf : ∀ i < 168, f i ≤ 2^48) (hg : ∀ i < 168, g i ≤ 2^48) :
    apply c d (forward 128 168 f) (forward 128 168 g) =
      forward 128 168 (fun i => cell c d (f i) (g i)) := by
  rw [apply,prepare_eq hc hd hf hg]
  exact Lanes.divide_eq (fun i hi =>
    lt_of_le_of_lt (pre_ok hc hd (hf i hi) (hg i hi)).2.1 (by decide))

set_option maxHeartbeats 100000 in
theorem tile_eq {c d k : Nat} {f g : Nat → Nat} (hc : c < 2^64) (hd : d < 2^64)
    (hf : ∀ i < 168, f i ≤ 2^48) (hg : ∀ i < 168, g i ≤ 2^48) (hk : k < 21) :
    digit 1024 (apply c d (forward 128 168 f) (forward 128 168 g)) k =
      forward 128 8 (fun j => cell c d (f (8*k+j)) (g (8*k+j))) := by
  rw [apply_eq hc hd hf hg]
  exact Lanes.slice (n:=21) (k:=k) (m:=8) (w:=128) (f:=fun i => cell c d (f i) (g i))
    (fun i hi => lt_of_le_of_lt (cell_ok hc hd (hf i hi) (hg i hi)).1 (by decide)) hk

#print axioms cell_ok
#print axioms tile_eq
end TrackMidpoint.LowWord
