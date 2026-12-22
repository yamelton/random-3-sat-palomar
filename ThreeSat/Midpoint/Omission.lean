module
public import ThreeSat.Midpoint.Weights
import all ThreeSat.Midpoint.Weights
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Midpoint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights


open ThreeSat.Mesh


variable {A B : Chart} {i n m : ℕ} {G : Densities}

theorem flip_cap (p : Key) :
    capS 14 rowCap (reflect p) = capS 14 rowCap p := by
  simp only [capS,weightAt,blanket,flip_freq]
  rw [← Weights.even (-abscissa _ _) _,abs_neg,Weights.even]; rfl

def factor (p : Key) :=
  (if p.1=1 then 85 else 27)*‖divisor p.1 (abscissa 14 p.2)‖

theorem cap_formula (hg : Canonical G) (p : Key) :
    2*capS 14 rowCap p = paid G true p * factor p := by
  rw [capS,weightAt,blanket,rowCap,mul_assoc _ (Mesh.scale _),← numerator_scale hg _
    (abscissa_ne (by norm_num) _)]
  simp only [paid,if_true,Mesh.s,weightAt,factor]
  ring

theorem major_ok (p : Key) : Holds (major p) (factor p) := by
  let z := abscissa 14 p.2
  have he : Holds (freq D0 p.2) z := by
    simpa [D0,z] using freq_ok (show 0<D0 by decide) p.2
  have hs : Holds (freq D0 p.2 * freq D0 p.2) (z^2) := by rw [sq]; exact he.mul he
  by_cases h : p.1=0
  · have hd : ‖divisor p.1 z‖ = 1+z^2*4 := by
      rw [h,divisor]
      change ‖1+4*(z:ℂ)^2‖ = _
      rw [show (1:ℂ)+4*(z:ℂ)^2=((1+z^2*4:ℝ):ℂ) by push_cast; ring,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    change Holds _ ((if p.1=1 then 85 else 27)*‖divisor p.1 z‖)
    rw [hd,if_neg (by omega : p.1≠1),mul_comm]
    have hw := (Enclosure.one.add (hs.scale 4)).scale 27
    push_cast at hw
    simp only [major,if_pos h]
    exact hw
  by_cases h₁ : p.1=1
  · have hd : ‖divisor p.1 z‖ = z^2 := by
      simp only [h₁,divisor,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    change Holds _ ((if p.1=1 then 85 else 27)*‖divisor p.1 z‖)
    rw [hd,if_pos h₁,mul_comm]
    have hw := hs.scale 85
    push_cast at hw
    simp only [major,if_neg h,if_pos h₁]
    exact hw
  have hd : divisor p.1 (abscissa 14 p.2) = 1 := by
    obtain ⟨j,hj⟩ : ∃ j, p.1 = j+2 := ⟨p.1-2, by omega⟩
    rw [hj,divisor]
  simp only [major,if_neg h,if_neg h₁,factor,hd,norm_one,mul_one]
  simpa using integer 27

theorem left_ok (hg : Canonical G) (ha : Sound true A) (hi : i < A.size) :
    ↑(lower true (pick A i)) ≤
      (capS 14 rowCap (pick A i) + capS 14 rowCap (reflect (pick A i))) * (D:ℝ) := by
  have hw := (paid_ok hg true (point ha hi)).mul (major_ok (pick A i))
  rw [← cap_formula hg] at hw
  rw [flip_cap,← two_mul,lower]
  simp only [if_true,Int.cast_max,Int.cast_zero]
  exact max_le (mul_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (mul_nonneg (rowCap_nn _) (density_nn _ _)) (by norm_num))) dpos.le) hw.low

theorem right_ok (hg : Canonical G) (hb : Sound false B) (hi : i < B.size) :
    ↑(lower false (pick B i)) ≤ capT 14 (fun _ => 1) (pick B i) * (D:ℝ) := by
  have hw := (paid_ok hg false (point hb hi)).low
  simp only [paid,Bool.false_eq_true,if_false,Mesh.t,weightAt,hg.rows] at hw
  simp only [lower,Bool.false_eq_true,if_false,Int.cast_max,Int.cast_zero,capT,weightAt,
    blanket,id_eq,one_mul]
  exact max_le (mul_nonneg (div_nonneg (density_nn _ _) (by norm_num)) dpos.le) hw

end ThreeSat.Midpoint

