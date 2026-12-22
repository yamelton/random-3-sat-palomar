module
public import TrackSharpFront.Keys
import all TrackSharpFront.Keys
public import TrackSharpSum.Spec
import all TrackSharpSum.Spec
public import TrackSharpValue.Spec
import all TrackSharpValue.Spec
@[expose] public section


/-! The table rounds the pointwise minimum up only once. The numerator
of the squared complex coefficient is computed exactly before rounding. -/
namespace TrackSharpFront
open ThreeSat Packet Radar TrackMidpoint TrackSharpSum
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem abs_cast (k : ℤ) : (k.natAbs : ℝ) = |(k:ℝ)| := by
  rw [Nat.cast_natAbs,Int.cast_abs]

private theorem sq_cast (k : ℤ) : (↑(k.natAbs^2) : ℝ) = (k:ℝ)^2 := by
  rw [Nat.cast_pow,abs_cast,sq_abs]

private theorem u_cast (k : ℤ) : (u k:ℝ) = (1+2*(k:ℝ))^2 := by
  rw [u,sq_cast]
  push_cast
  rfl

private theorem sq_eq (p : Beam) :
    (sq p.key.1 p.key.2 : ℝ) = 28^4*Curvature.coeff (colS p)^2 := by
  rw [Curvature.coeff,←exponentS,norm_mul,mul_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  simp only [sq,Nat.cast_mul,Nat.cast_add,u_cast,sq_cast,exponent,power,if_true]
  push_cast
  ring

private theorem den_pos : 0 < (den:ℝ) := by exact_mod_cast (show 0 < den by decide)

private theorem mul_min (x y : ℝ) :
    min x y * den = min (x * den) (y * den) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right h den_pos.le)]
  rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right h den_pos.le)]

private theorem basic_eq (p : Beam) :
    (basic p.key.1 p.key.2:ℝ) = TrackSharpValue.basic p * den := by
  by_cases h : p.key.1 = 1
  · rw [basic,if_pos h,TrackSharpValue.basic,if_pos h,mul_min,←exponentS,Nat.cast_min]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,u_cast,exponent]
    congr 1
    unfold den
    push_cast
    ring
  rw [basic,if_neg h,TrackSharpValue.basic,if_neg h,Nat.cast_mul,Nat.cast_ofNat]

private theorem slope_eq (e : ℕ) (p : Beam) :
    (↑(if p.key.1 = 0 then low e else high e) : ℝ) =
      TrackSharpValue.slope (e/10^8) p * base := by
  unfold TrackSharpValue.slope low high base
  split <;> push_cast <;> ring

private theorem short_eq (e : ℕ) (p : Beam) :
    (short e p.key.1 p.key.2 : ℝ) =
      TrackSharpValue.small (e/10^8) p * (28*10^8) := by
  unfold short TrackSharpValue.small
  rw [←exponentS]
  simp only [exponent,abs_div,abs_of_pos (show (0:ℝ)<28 by norm_num)]
  by_cases h : p.key.1 = 0
  · simp only [if_pos h,Nat.cast_mul,Nat.cast_add,abs_cast]
    push_cast
    ring
  simp only [if_neg h,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ p.key.1 by omega),abs_cast]
  push_cast
  ring

theorem coeff_eq (pol : Bool) (e : ℕ) (p : Beam) :
    (coeff pol e p.key.1 p.key.2:ℝ) = TrackSharpValue.front pol (e/10^8) p * den := by
  cases pol
  · simp only [coeff,Bool.false_eq_true,if_false,TrackSharpValue.front,mul_min,
      Nat.cast_min,Nat.cast_mul,Nat.cast_pow,basic_eq,slope_eq,sq_eq]
    congr 1
    unfold den
    push_cast
    ring
  simp only [coeff,if_true,TrackSharpValue.front,mul_min,Nat.cast_min,Nat.cast_mul,
    Nat.cast_pow,basic_eq,short_eq]
  congr 1
  unfold den base
  push_cast
  ring

private theorem up_bound (x : ℕ) : (10:ℝ)^12 * x ≤ (den:ℝ) * up x := by
  have hp : 0 < den := by decide
  have hd := Nat.div_add_mod (10^12*x+(den-1)) den
  have hm := Nat.mod_lt (10^12*x+(den-1)) hp
  have hu : 10^12*x ≤ den * up x := by unfold up; omega
  exact_mod_cast hu

theorem rounded (pol : Bool) (e : ℕ) (p : Beam) :
    TrackSharpValue.front pol (e/10^8) p ≤
      (up (coeff pol e p.key.1 p.key.2):ℝ) / 10^12 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr
  apply le_of_mul_le_mul_right _ den_pos
  have h := up_bound (coeff pol e p.key.1 p.key.2)
  rw [coeff_eq] at h
  linarith only [h]

theorem price_ok (pol : Bool) (e : ℕ) (p : Beam) :
    eta p ^ 2 * TrackSharpValue.front pol (e/10^8) p ≤
      (price pol e (item p):ℝ) / (frontScale:ℝ) := by
  apply (mul_le_mul_of_nonneg_left (rounded pol e p) (sq_nonneg (eta p))).trans_eq
  simp only [price,item,Int.ofNat_eq_coe,Int.cast_natCast,Nat.cast_mul,sq_cast,eta,Radar.W,frontScale]
  push_cast
  rw [sq_abs]
  ring

private theorem split_price (pol : Bool) (e : ℕ) (p : Beam) (x : Item) (hx : x = item p) :
    eta p ^ 2 * TrackSharpValue.front pol (e/10^8) p ≤
      ((if p.key.1 = 0 then (if x.key.1 = 0 then price pol e x else 0)
          else (if x.key.1 = 0 then 0 else price pol e x) : ℤ) : ℝ) / (frontScale:ℝ) := by
  subst x
  by_cases h : p.key.1 = 0
  · have h' : (item p).key.1 = 0 := h
    rw [if_pos h,if_pos h']
    exact price_ok pol e p
  have h' : (item p).key.1 ≠ 0 := h
  rw [if_neg h,if_neg h']
  exact price_ok pol e p

theorem table (pol : Bool) (e : ℕ) :
    FrontTable frontData (fun i => TrackSharpValue.front pol (e/10^8) (beam frontData i))
      (f0 pol e) (f1 pol e) := by
  constructor
  · intro i _
    unfold f0 f1 price
    split
    · exact ⟨Int.ofNat_nonneg _,le_rfl⟩
    exact ⟨le_rfl,Int.ofNat_nonneg _⟩
  intro i hi
  rw [f0,f1]
  exact split_price pol e (beam frontData i) (face i) (face_eq i hi)

#print axioms coeff_eq
#print axioms table
end TrackSharpFront
