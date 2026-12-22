module
public import ThreeSat.Batch.Cache
import all ThreeSat.Batch.Cache
@[expose] public section


/-! The two final divisions contribute less than two units in
the last place. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Batch

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure

open ThreeSat.Spectrum (Densities)


open ThreeSat.Curvature (design)

def readU (u : ℤ) := (u:ℝ)/10^9
def fee (m : ℕ) (u : ℤ) :=
  (design.cap+1/100000)*Info.weight m*(readU u)^2
def main (m : ℕ) (u v : ℤ) (x : ℝ) (i j : ℕ) :=
  Linear.eye (1-fee m u) i j + 2 * readU u * readU v * x

def num (z : ℤ) := (z:ℝ)/Linear.norm

theorem floor_error (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |(a:ℝ)/b - num (Linear.norm*a/b)| ≤ 1/(Linear.norm:ℝ) := by
  have hw := floor_bounds (Linear.norm*a) hb
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hd := Linear.norm_pos
  rw [Int.cast_mul] at hw
  have hl := (le_div_iff₀ hp).mpr hw.1
  have hh := (div_le_iff₀ hp).mpr hw.2
  rw [num,le_div_iff₀ hd,← abs_of_pos hd,← abs_mul,abs_of_pos hd,sub_mul,div_mul_cancel₀ _ hd.ne',
    div_mul_eq_mul_div,abs_le,mul_comm (a:ℝ) (Linear.norm:ℝ)]
  constructor <;> linarith only [hl,hh]

theorem levy_error (m : ℕ) (u : ℤ) :
    |fee m u - num (levy m u)| ≤ 1/(Linear.norm:ℝ) := by
  refine le_trans (le_of_eq ?_) (floor_error (50000359*u*u)
    (show (0:ℤ)<35900000 * 10^18 * ((m:ℤ)+1) * ((m:ℤ)+2) by positivity))
  rw [levy,fee,Split.Design.cap,show design.τ=282/1000 by rfl,Info.weight,readU]
  push_cast
  congr 2
  field_simp
  ring

theorem term_error (u v w : ℤ) :
    |2*readU u*readU v*scaled w -
      num (Linear.norm*(2*u*v*w)/(S*S*10^18))| ≤ 1/(Linear.norm:ℝ) := by
  refine le_trans (le_of_eq ?_) (floor_error (2*u*v*w)
    (show (0:ℤ)<S*S*10^18 by norm_num [S]))
  unfold scaled readU
  push_cast
  congr 2
  ring

theorem entry_error (m : ℕ) (u v w : ℤ) (i j : ℕ) {x : ℝ}
    (hu : |readU u| ≤ 9) (hv : |readU v| ≤ 9) (hx : |x-scaled w| ≤ 12/10^9) :
    |main m u v x i j - num (entry m u v w i j)| ≤ 3/10^6 := by
  have hh :
      |Linear.eye (1-fee m u) i j - num (Linear.delta (Linear.norm-levy m u) i j)| ≤
        1/(Linear.norm:ℝ) := by
    have e := Linear.norm_pos
    by_cases h : i=j
    · rw [Linear.eye,Linear.delta,if_pos h,if_pos h,num,Int.cast_sub,sub_div,div_self e.ne',
        sub_sub_sub_cancel_left,abs_sub_comm]
      exact levy_error m u
    rw [Linear.eye,Linear.delta,if_neg h,if_neg h,num,Int.cast_zero,zero_div,sub_self,abs_zero]
    positivity
  have ht := mul_le_mul (mul_le_mul hu hv (abs_nonneg _) (by norm_num)) hx (abs_nonneg _)
    (by norm_num)
  rw [← abs_mul,← abs_mul] at ht
  have he := abs_le.mp (term_error u v w)
  rw [main,entry,num,Int.cast_add,add_div]
  unfold num at he hh
  rw [abs_le]
  have hw : 2/(Linear.norm:ℝ) + 2*(9*9*(12/10^9)) ≤ 3/10^6 := by norm_num [Linear.norm]
  rw [show 2/(Linear.norm:ℝ) = 1/(Linear.norm:ℝ) + 1/(Linear.norm:ℝ) by ring] at hw
  constructor <;> linarith only [he.1,he.2,(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp ht).1,(abs_le.mp ht).2,hw]

end ThreeSat.Batch
