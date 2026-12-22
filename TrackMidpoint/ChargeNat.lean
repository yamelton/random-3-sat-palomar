module
public import TrackMidpoint.ChargeBound
import all TrackMidpoint.ChargeBound
public import TrackMidpoint.Vector
import all TrackMidpoint.Vector
@[expose] public section


/-! The kernel performs the three nonnegative products, two shifts and
absolute-difference calculation in the same units as the original bill.
The phase is biased by 2D so no sign branch is needed in a coordinate. -/
namespace TrackMidpoint.Charge
open ThreeSat ThreeSat.Enclosure ThreeSat.Radar TrackBatch

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def topNum (n gain offset : Nat) (x y : Radix.Data) :=
  Nat.add (Nat.shiftLeft (Radix.pos 128 n (2^47) (2^62) x y) 466)
    (Nat.add (Nat.shiftLeft gain 261) (Nat.shiftLeft offset 260))

def lowNum (gain z : Nat) (x y : Radix.Data) :=
  Nat.add (Nat.shiftLeft (Radix.neg (2^47) (2^62) x y) 466) (Nat.mul gain z)

def component (n H U Z w : Nat) (x y : Radix.Data) :=
  let gain := Nat.mul H w
  costOf (topNum n gain (Nat.mul U w) x y) (lowNum gain Z x y)

def pairCost (n H U R I w : Nat) (x z y : Radix.Data) :=
  Nat.add (component n H U R w x y) (component n H 0 I w z y)

def index (k : Int) := (1+2*k).natAbs / 2
def sign (k : Int) (z : Nat) := if 0 ≤ k then z else Nat.sub (2^262) z

def estimate (n : Nat) (y : Radix.Data) (h u v : Nat → Nat) (B : Nat) (q : PackedBeam) :=
  let k := index q.key.2
  pairCost n (h q.key.1) B (u k) (sign q.key.2 (v k)) q.wt.toNat q.re q.im y

theorem castAdd (x y : Nat) :
    (Nat.add x y : Int) = (x:Int)+(y:Int) := rfl
private theorem castMul (x y : Nat) :
    (Nat.mul x y : Int) = (x:Int)*(y:Int) := rfl
private theorem castShift (x k : Nat) :
    (Nat.shiftLeft x k : Int) = (x:Int)*2^k := by
  change ((x <<< k : Nat):Int) = _
  rw [Nat.shiftLeft_eq]
  push_cast
  rfl

private theorem numbers_aux (p q H U Z w : Nat) {h z b : Box}
    (hh : Positive h H 32) (hz : Phase z Z) (hb : Positive b U 2) :
    (Nat.add (Nat.shiftLeft p 466) (Nat.add (Nat.shiftLeft (Nat.mul H w) 261)
      (Nat.shiftLeft (Nat.mul U w) 260)) : Int) -
    (Nat.add (Nat.shiftLeft q 466) (Nat.mul (Nat.mul H w) Z) : Int) =
    residual ((p : Int) - q) h z b w := by
  have he : z.mid = (Z:Int)-2*D := by have := hz.1; omega
  simp only [castAdd,castMul,castShift,residual,ideal,hh.1,he,hb.1]
  rw [show (2:Int)^466 = 2^163*(D*W) by decide,show (2:Int)^261 = 2*D by decide,
    show (2:Int)^260 = D from rfl]
  ring

theorem numbers (n H U Z w : Nat) (x y : Radix.Data) {h z b : Box}
    (hh : Positive h H 32) (hz : Phase z Z) (hb : Positive b U 2) :
    (topNum n (Nat.mul H w) (Nat.mul U w) x y : Int) -
      (lowNum (Nat.mul H w) Z x y : Int) =
    residual (Radix.inner 128 n (2^47) (2^62) x y) h z b w := by
  exact numbers_aux (Radix.pos 128 n (2^47) (2^62) x y)
    (Radix.neg (2^47) (2^62) x y) H U Z w hh hz hb

theorem component_eq (n H U Z w : Nat) (x y : Radix.Data) {h z b : Box}
    (hh : Positive h H 32) (hz : Phase z Z) (hb : Positive b U 2) :
    (component n H U Z w x y:Int) =
      (|residual (Radix.inner 128 n (2^47) (2^62) x y) h z b w|/(D*W) + radius)^2 := by
  rw [component,costOf_eq,numbers n H U Z w x y hh hz hb]

theorem component_le (n H U Z w : Nat) (x y : Radix.Data) {h z b : Box}
    (hh : Positive h H 32) (hz : Phase z Z) (hb : Positive b U 2)
    (hw : (w:Int) ≤ 5*W) :
    (prediction (Radix.inner 128 n (2^47) (2^62) x y) - GoalBox h z b w).size^2 ≤
      (component n H U Z w x y:Int) := by
  rw [component_eq n H U Z w x y hh hz hb]
  exact squared_bound _ (goodPositive hh) (goodPhase hz) (goodPositive hb)
    (Int.natCast_nonneg _) hw

theorem component_neg (n H Z w : Nat) (x y : Radix.Data) {h z : Box}
    (hh : Positive h H 32) (hz : Phase z Z) (hw : (w:Int) ≤ 5*W) :
    (prediction (-(Radix.inner 128 n (2^47) (2^62) x y)) - GoalBox h (-z) 0 w).size^2 ≤
      (component n H 0 Z w x y:Int) := by
  have zero : Positive 0 0 2 := by decide
  rw [component_eq n H 0 Z w x y hh hz zero]
  have e (d : Int) : residual (-d) h (-z) 0 w = -residual d h z 0 w := by
    change (-d)*2^163*(D*W) - (h.mid*(-z.mid)-0*D)*(w:Int) =
      -(d*2^163*(D*W) - (h.mid*z.mid-0*D)*(w:Int))
    ring
  have hp := squared_bound (-(Radix.inner 128 n (2^47) (2^62) x y))
    (goodPositive hh) (goodPhase (phaseNeg hz)) goodZero (Int.natCast_nonneg _) hw
  rw [e,abs_neg] at hp
  exact hp

theorem space {n : Nat} (hn : n ≤ 166) : n*n*(2^48*2^63) < Radix.base 128 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn))
    (show 166*166*(2^48*2^63) < Radix.base 128 by decide)

def VectorOK (n : Nat) (y : Radix.Data) (V : Linear.Big) :=
  Radix.Represents true 128 n (2^62) (2^63) y (Linear.val V)

theorem prediction_eq {n : Nat} {x y : Radix.Data} {A V : Linear.Big}
    (hn : 0 < n) (hu : n ≤ 166)
    (hx : Radix.Represents false 128 n (2^47) (2^48) x (Linear.val A))
    (hy : VectorOK n y V) :
    predictor (Linear.split n radix A) (Linear.split n radix V) =
      prediction (Radix.inner 128 n (2^47) (2^62) x y) := by
  rw [Radix.inner_exact radix hn (space hu) hx hy]
  rfl

theorem prediction_neg {n : Nat} {x y : Radix.Data} {A V : Linear.Big}
    (hn : 0 < n) (hu : n ≤ 166)
    (hx : Radix.Represents false 128 n (2^47) (2^48) x (Linear.val A))
    (hy : VectorOK n y V) :
    predictor (Linear.split n radix (A.map (- ·))) (Linear.split n radix V) =
      prediction (-(Radix.inner 128 n (2^47) (2^62) x y)) := by
  rw [predictor,prediction,Radix.inner_exact radix hn (space hu) hx hy,
    Linear.exactDot_eq,Linear.exactDot_eq,← Finset.sum_neg_distrib]
  have he : ∀ i, Linear.val (A.map (- ·)) i = -Linear.val A i :=
    fun i => Linear.get_map A (- ·) i 0 0 (by decide)
  simp only [he,neg_mul]

end TrackMidpoint.Charge
