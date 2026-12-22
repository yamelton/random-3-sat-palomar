module
public import TrackMidpoint.ChargeBasis
import all TrackMidpoint.ChargeBasis
public import TrackBatch.Radix
import all TrackBatch.Radix
@[expose] public section


/-! A coordinate's target midpoint is obtained by two floors. The ideal
numerator over D*W differs by at most six units in the original scale.
A single radius covers these roundings and all input errors. -/
namespace TrackMidpoint.Charge
open ThreeSat ThreeSat.Enclosure ThreeSat.Radar

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def tolerance : Int := 2^115
def radius : Int := 2^215 + 2^128
def GoalBox (h z b : Box) (w : Int) := ((h*z-b).scale w).div W
def prediction (d : Int) : Box := ⟨d*2^163,32*2^210⟩
def ideal (h z b : Box) (w : Int) := (h.mid*z.mid-b.mid*D)*w
def residual (d : Int) (h z b : Box) (w : Int) :=
  d*2^163*(D*W) - ideal h z b w

def Good (x : Box) (limit : Int) : Prop :=
  mag x.mid ≤ limit * D ∧ 0 ≤ x.err ∧ x.err ≤ tolerance

private theorem D_pos : 0 < D := by decide
private theorem W_pos : 0 < W := by decide
private theorem denom_pos : 0 < D*W := by decide
private theorem tol_ge : 2 ≤ tolerance := by decide
private theorem tol_le : tolerance ≤ D := by decide

theorem goodPositive {x : Box} {m l : Nat} (h : Positive x m l) : Good x l := by
  obtain ⟨he,hp,hn,hu⟩ := h
  refine ⟨?_,hn,hu⟩
  rw [mag,he,max_eq_left (by omega)]
  exact hp

theorem goodPhase {x : Box} {m : Nat} (h : Phase x m) : Good x 2 := by
  obtain ⟨he,hp,hn,hu⟩ := h
  refine ⟨?_,hn,hu⟩
  rw [mag,max_le_iff]
  omega

theorem goodZero : Good 0 2 := by
  unfold Good
  decide

theorem phaseNeg {x : Box} {m : Nat} (h : Phase x m) : Phase (-x) (2^262-m) := by
  obtain ⟨he,hp,hn,hu⟩ := h
  change -x.mid+2*D = ((2^262-m : Nat):Int) ∧ ((2^262-m : Nat):Int) ≤ 4*D ∧
    0 ≤ x.err ∧ x.err ≤ 2^115
  rw [show 4*D = ((2^262 : Nat) : Int) by decide] at hp ⊢
  have hq : 4*D = ((2^262 : Nat) : Int) := by decide
  omega

private theorem mag_pos (x : Int) : 0 ≤ mag x := by rw [mag,← abs_eq_max_neg]; exact abs_nonneg _

private theorem mul_error {h z b : Box} (hh : Good h 32) (hz : Good z 2) (hb : Good b 2) :
    0 ≤ (h*z-b).err ∧ (h*z-b).err ≤ 37*tolerance := by
  have hc : mag z.mid + z.err ≤ 3*D := by
    have := tol_le
    have := hz.1
    have := hz.2.2
    omega
  have hs : 0 ≤ mag z.mid + z.err := add_nonneg (mag_pos _) hz.2.1
  let a := mag h.mid*z.err + h.err*(mag z.mid + z.err)
  have hlo : 0 ≤ a := add_nonneg (mul_nonneg (mag_pos _) hz.2.1) (mul_nonneg hh.2.1 hs)
  have hhi : a ≤ 35*tolerance*D := by
    calc
      a ≤ 32*D*tolerance + tolerance*(3*D) :=
        add_le_add (mul_le_mul hh.1 hz.2.2 hz.2.1 (by have := D_pos; omega))
          (mul_le_mul hh.2.2 hc hs (by have := tol_ge; omega))
      _ = 35*tolerance*D := by ring
  have hlo' := Int.ediv_nonneg hlo (le_of_lt D_pos)
  have hhi' := Int.ediv_le_of_le_mul D_pos hhi
  change 0 ≤ a/D + 2 + b.err ∧ a/D + 2 + b.err ≤ 37*tolerance
  have := tol_ge
  have := hb.2.1
  have := hb.2.2
  omega

private theorem goal_error {h z b : Box} {w : Int}
    (hh : Good h 32) (hz : Good z 2) (hb : Good b 2)
    (hw : 0 ≤ w) (hc : w ≤ 5*W) :
    0 ≤ (GoalBox h z b w).err ∧ (GoalBox h z b w).err ≤ 185*tolerance+2 := by
  obtain ⟨hl,hu⟩ := mul_error hh hz hb
  have hp := mul_nonneg hl hw
  have hq : (h*z-b).err*w ≤ 185*tolerance*W := by
    calc
      _ ≤ 37*tolerance*(5*W) := mul_le_mul hu hc hw (hl.trans hu)
      _ = _ := by ring
  change 0 ≤ (h*z-b).err*mag w/W+2 ∧ (h*z-b).err*mag w/W+2 ≤ 185*tolerance+2
  rw [mag,max_eq_left (by omega)]
  have := Int.ediv_nonneg hp (le_of_lt W_pos)
  have := Int.ediv_le_of_le_mul W_pos hq
  omega

private theorem floors (x b w : Int) (hw : 0 ≤ w) (hc : w ≤ 5*W) :
    0 ≤ (x-b*D)*w - ((x/D-b)*w/W)*(D*W) ∧
     (x-b*D)*w - ((x/D-b)*w/W)*(D*W) ≤ 6*(D*W) := by
  have he : (x-b*D)*w - ((x/D-b)*w/W)*(D*W) = (x%D)*w + ((x/D-b)*w%W)*D := by
    rw [Int.emod_def x D,Int.emod_def _ W]
    ring
  rw [he]
  have hd := le_of_lt D_pos
  constructor
  · exact add_nonneg (mul_nonneg (Int.emod_nonneg _ D_pos.ne') hw)
      (mul_nonneg (Int.emod_nonneg _ W_pos.ne') hd)
  · calc
      _ ≤ D*(5*W) + W*D :=
        add_le_add (mul_le_mul (Int.emod_lt_of_pos _ D_pos).le hc hw hd)
          (mul_le_mul_of_nonneg_right (Int.emod_lt_of_pos _ W_pos).le hd)
      _ = _ := by ring

private theorem magnitude {x y : Int}
    (h : 0 ≤ x*(D*W)-y ∧ x*(D*W)-y ≤ 6*(D*W)) :
    |x| ≤ |y|/(D*W)+6 := by
  have hm : |x*(D*W)| ≤ |y|+6*(D*W) := by
    have h₀ := denom_pos
    have h₁ := le_abs_self y
    have h₂ := neg_abs_le y
    rw [abs_le]
    omega
  rw [abs_mul,abs_of_pos denom_pos] at hm
  have hc : |x|-6 ≤ |y|/(D*W) := by
    rw [Int.le_ediv_iff_mul_le denom_pos,sub_mul]
    omega
  omega

theorem squared_bound (d : Int) {h z b : Box} {w : Int}
    (hh : Good h 32) (hz : Good z 2) (hb : Good b 2)
    (hw : 0 ≤ w) (hc : w ≤ 5*W) :
    (prediction d - GoalBox h z b w).size^2 ≤
      (|residual d h z b w|/(D*W)+radius)^2 := by
  let g := GoalBox h z b w
  have he : (d*2^163-g.mid)*(D*W)-residual d h z b w = ideal h z b w-g.mid*(D*W) := by
    unfold residual
    ring
  have hf : 0 ≤ ideal h z b w-g.mid*(D*W) ∧ ideal h z b w-g.mid*(D*W) ≤ 6*(D*W) :=
    floors (h.mid*z.mid) b.mid w hw hc
  rw [← he] at hf
  have hp := magnitude hf
  have hg : 0 ≤ g.err ∧ g.err ≤ 185*tolerance+2 := goal_error hh hz hb hw hc
  have hr : 32*2^210 + 185*tolerance + 2 + 6 ≤ radius := by decide
  change (mag (d*2^163-g.mid) + (32*2^210 + g.err))^2 ≤ _
  apply pow_le_pow_left₀
  · have := mag_pos (d*2^163-g.mid)
    omega
  rw [mag,← abs_eq_max_neg]
  omega

def costOf (p q : Nat) :=
  let dist := Nat.add (Nat.sub p q) (Nat.sub q p)
  let r := Nat.add (Nat.shiftRight dist 303) (2^215 + 2^128)
  Nat.mul r r

theorem costOf_eq (p q : Nat) :
    (costOf p q : Int) = (|((p : Int)-(q : Int))| / (D*W) + radius)^2 := by
  let a := (p-q)+(q-p)
  have ha : (a:Int) = |(p:Int)-(q:Int)| := by
    rw [abs_eq_max_neg,Int.max_def]
    unfold a
    split <;> omega
  change ((((a >>> 303) + (2^215+2^128)) * ((a >>> 303) + (2^215+2^128)) : Nat) : Int) = _
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_mul,Int.natCast_add,Int.natCast_ediv,ha,
    show ((2^303:Nat):Int) = D*W by decide,
    show (((2^215+2^128):Nat):Int) = radius by decide,pow_two]

end TrackMidpoint.Charge
