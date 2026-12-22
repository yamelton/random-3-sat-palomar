module
public import ThreeSat.Weights.Initial
import all ThreeSat.Weights.Initial
public import ThreeSat.Mesh.Tensor
import all ThreeSat.Mesh.Tensor
public import ThreeSat.Binomial.Basis
import all ThreeSat.Binomial.Basis
@[expose] public section


/-! Interpretation of the finite sample arrays at any admissible
choice of frequency and resolution. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Weights

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open Complex (I)

open ThreeSat.Spectrum ThreeSat.Mesh

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024


theorem top_ok {A : Densities} (ha : Canonical A) {x : Box} {t : ℝ} (h : Holds x |t|)
    (ht : |t| ∈ Icc (1/1000:ℝ) 1000) (n : ℕ) :
    Holds (top x n) (numerator A n t) := by
  have hn := (abs_pos.mp (lt_of_lt_of_le (by norm_num) ht.1))
  have he (j : ℕ) : Holds (rho x j) (density j t) := by
    rw [← even t j]; exact rho_ok h ht j
  have hh : Holds (x*x) (t^2) := by rw [← sq_abs t,sq]; exact h.mul h
  match n with
  | 0 =>
    have h₀ : numerator A 0 t = (density 0 t*4)/(1+t^2*4) := by
      rw [← ha.rows,denominator,numerator]; ring_nf
    rw [top,h₀]
    have hw := (he 0).scale 4
    have hu := Enclosure.one.add (hh.scale 4)
    push_cast at hw hu
    exact hw.quot hu (by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ t^2*4)) dpos.le)
      norm_num [D])
  | 1 =>
    have h₁ : numerator A 1 t = density 1 t / t^2 :=
      (eq_div_iff (pow_ne_zero _ hn)).mpr (ha.central _ hn)
    rw [top,h₁]
    have h₂ := pow_le_pow_left₀ (by norm_num) ht.1 2
    rw [sq_abs] at h₂
    exact (he 1).quot hh (le_trans (by norm_num [D]) (mul_le_mul_of_nonneg_right h₂ dpos.le))
  | j+2 =>
    have hj : numerator A (j+2) t = density j t/(j+1:ℝ)/(j+2:ℝ) := by
      rw [← ha.rows,denominator,numerator]
      field_simp
    rw [top,hj]
    have hw := ((he j).div (show 0<(j:ℤ)+1 by positivity)).div
      (show 0<(j:ℤ)+2 by positivity)
    push_cast at hw; exact hw

variable {N : ℕ}

theorem freq_ok (hn : 0 < N) (i : ℤ) :
    Holds (freq N i) (abscissa N i) := by
  have hh := rat (1+2*i) (show (0:ℤ)<2*N by positivity)
  push_cast at hh
  unfold freq abscissa
  convert hh using 1
  ring

theorem abs_freq (hn : 0 < N) (i : ℤ) :
    Holds (Box.rat (mag (1+2*i)) (2*N)) |abscissa N i| := by
  have hh := rat (mag (1+2*i)) (show (0:ℤ)<2*N by positivity)
  rw [magnitude,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat] at hh
  rw [show abscissa N i=(1+2*(i:ℝ))/(↑(2*(N:ℤ)):ℝ) by
    unfold abscissa; push_cast; ring,abs_div,abs_of_pos (by positivity : (0:ℝ)<↑(2*(N:ℤ)))]
  exact hh

def Grid (N : ℕ) (p : Key) := abscissa N p.2
def massAt (A : Densities) (a : Bool) (N : ℕ) (p : Key) :=
  if a then s A N p else t A N p

theorem wt_ok {A : Densities} (ha : Canonical A) (hn : 0 < N) {p : Key}
    (ht : |Grid N p| ∈ Icc (1/1000:ℝ) 1000) (a : Bool) :
    Holds (wt a N p) (massAt A a N p) := by
  let x := Box.rat (mag (1+2*p.2)) (2*N)
  have he : Holds x |Grid N p| := abs_freq hn _
  have hd : 0 < (N:ℤ) := by positivity
  cases a
  · have hh := (rho_ok he ht p.1).div hd
    rw [Int.cast_natCast,even,← ha.rows] at hh
    exact hh
  · have hh := (top_ok ha he ht p.1).div hd
    rw [Int.cast_natCast] at hh; exact hh

end ThreeSat.Weights
