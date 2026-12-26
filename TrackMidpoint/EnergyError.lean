module
public import TrackMidpoint.EnergyInput
import all TrackMidpoint.EnergyInput
@[expose] public section

/-!
For a small ray, omit its phase term and round the real anchor down to
50 fractional bits. Bound the total discarded numerator by 2^517 before
the original division by 2^303. After that division, 2^216 covers this
loss and the entire charge radius. Apply (a+b)^2 ≤ 2a^2 + 2b^2 to turn
the residual into a sum of squares plus a fixed cost per coordinate.
-/
namespace TrackMidpoint.Energy
open TrackBatch Radix Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open Charge

private theorem cost_le {p q : Nat} {s : Int}
    (h : |(p:Int) - q - s*2^466| ≤ 2^517) :
    (costOf p q : Int) ≤ 2^327*s^2 + 2^433 := by
  rw [costOf_eq]
  have ht : |(p:Int)-q| ≤ |s| * 2^466 + 2^517 := by
    have := abs_sub_le (p: Int) (q+s*2^466) q
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (by decide : (0:Int) ≤ 2^466),
      ← sub_sub] at this
    omega
  change (|(p:Int)-q| / (2^303) + (2^215 + 2^128))^2 ≤ _
  have hn := abs_nonneg ((p:Int) - q)
  have he : |(p:Int)-q| / 2^303 + (2^215 + 2^128) ≤ |s| * 2^163 + 2^216 := by omega
  refine le_trans (pow_le_pow_left₀ (by omega) he 2) ?_
  have hsq := sq_nonneg (|s| * 2^163 - 2^216)
  rw [← sq_abs s]
  nlinarith only [hsq]

private theorem residual_eq (n H U Z w b v : Nat) (x y : Data) (s : Int)
    (hu : U*w = b*v)
    (hs : s = inner 128 n (2^47) (2^62) x y + 16*(v:Int)*(↑(b >>> 210) : Int)) :
    ((topNum n (Nat.mul H w) (Nat.mul U w) x y : Int) -
      lowNum (Nat.mul H w) Z x y - s*2^466) =
    (↑(b % 2^210 : Nat) : Int)*v*2^260 + (H:Int)*w*(2^261-Z) := by
  subst s
  unfold inner topNum lowNum
  simp only [show ∀ a b, Nat.add a b = a+b from fun _ _ => rfl,
    show ∀ a b, Nat.mul a b = a*b from fun _ _ => rfl,
    show ∀ a b, Nat.shiftLeft a b = a*2^b from Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,hu]
  have he : (b:Int) = ↑(b % 2^210 : Nat) + 2^210*(↑(b / 2^210 : Nat) : Int) := by
    exact_mod_cast (Nat.mod_add_div b (2^210)).symm
  push_cast
  push_cast at he
  linear_combination ↑v * (2: Int)^260 * he

private theorem error_le {H Z w b v : Nat} (hh : H ≤ 2^208)
    (hz : Z ≤ 2^262) (hw : w ≤ 2^46) (hv : v ≤ 2^46) :
    |(↑(b % 2^210 : Nat) : Int)*v*2^260 + (H:Int)*w*(2^261-Z)| ≤ 2^517 := by
  have ht : (↑(b % 2^210 : Nat) : Int) ≤ 2^210 := by
    exact_mod_cast (Nat.mod_lt b (by decide : 0 < 2^210)).le
  have ha : |(2:Int)^261 - Z| ≤ 2^261 := by rw [abs_le]; omega
  have hv' : (v:Int) ≤ 2^46 := by omega
  have hb : (H:Int)*w ≤ 2^208*2^46 := by
    exact mul_le_mul (by omega) (by omega) (by omega) (by decide)
  refine le_trans (abs_add_le ..) ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (↑(b % 2^210 : Nat) : Int)*v*2^260),
    abs_mul ((H:Int)*w),abs_of_nonneg (by positivity : 0 ≤ (H:Int)*w)]
  have he := mul_le_mul ht hv' (by omega) (by decide)
  have hf := mul_le_mul hb ha (abs_nonneg _) (by decide)
  omega

theorem component_bound {n w v H b U Z : Nat} {x y : Data}
    (hp : 0 < n) (hn : n ≤ 166) (hx : rowOK n x = true) (hy : inputOK n y b = true)
    (hh : H ≤ 2^208) (hz : Z ≤ 2^262) (hw : w ≤ 2^46) (hv : v ≤ 2^46)
    (hu : U*w = b*v) :
    (component n H U Z w x y : Int) ≤
      2^327*square (n+3) (plus n y b) (minus n y) (row n x v) + 2^433 := by
  change (component n H U Z w x y : Int) ≤ 2^327*(score n y b (row n x v))^2 + 2^433
  unfold component
  apply cost_le
  rw [residual_eq n H U Z w b v x y _ hu (score_eq hp hn hx hy v)]
  exact error_le hh hz hw hv

#print axioms component_bound
end TrackMidpoint.Energy
