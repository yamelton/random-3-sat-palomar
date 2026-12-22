module
public import ThreeSat.Mesh.Apply
import all ThreeSat.Mesh.Apply
public import ThreeSat.Spectrum.Frame
import all ThreeSat.Spectrum.Frame
@[expose] public section


/-! Identification of the normalized rows and their exact masses. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology Interval
noncomputable section

namespace ThreeSat.Mesh

open ThreeSat.Spectrum

structure Canonical (A : Densities) : Prop where
  rows : ∀ n t, denominator A n t = density n t
  central : ∀ t : ℝ, t ≠ 0 → numerator A 1 t*t^2 = density 1 t

def mass (n : ℕ) := (1/2:ℝ)^(n+1)
def mode : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => n
def scale : ℕ → ℝ
  | 0 => 4
  | 1 => 1
  | n+2 => 1 / (((n:ℝ)+1)*(n+2))
def outer (n : ℕ) := scale n * mass (mode n)
def divisor : ℕ → ℂ → ℂ
  | 0 => fun z => 1+4*z^2
  | 1 => fun z => z^2
  | _+2 => fun _ => 1

theorem scale_pos (n : ℕ) : 0 < scale n := by
  match n with
  | 0 | 1 | _+2 => simp only [scale]; positivity

theorem mass_pos (n : ℕ) : 0 < mass n := by unfold mass; positivity
theorem outer_pos (n : ℕ) : 0 < outer n := mul_pos (scale_pos _) (mass_pos _)

theorem mass_series : HasSum mass 1 := by
  convert!
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2) using 1
  norm_num

theorem outer_bound (n : ℕ) : outer n ≤ 4*mass n := by
  match n with
  | 0 | 1 => norm_num [outer,scale,mode,mass]
  | n+2 =>
    simp only [outer,scale,mode,mass,show n+2+1=n+1+2 from rfl,pow_add _ (n+1) 2]
    have he : 1/(((n:ℝ)+1)*(n+2)) ≤ 1 :=
      one_div_le_one_div_of_le zero_lt_one (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
        |>.trans_eq (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (1/2:ℝ)^(n+1))]

variable {A : Densities} (h : Canonical A)
include h

theorem Canonical.total (n : ℕ) : Mean volume (density n) (mass n) := by
  rw [← funext (h.rows n)]
  have he := side_mean A zero_lt_one zero_lt_one n
  convert! he.congr (g:=denominator A n) (fun t => by
    simp [Spectrum.mode,ThreeSat.Mellin.wave]) using 1
  simp only [mass,Spectrum.side,Spectrum.cross,pow_succ,one_mul]
  ring

theorem Canonical.top (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (numerator A n x:ℂ)*divisor n x = scale n*(density (mode n) x:ℂ) := by
  match n with
  | 0 =>
    simp only [divisor,scale,mode,← h.rows,denominator,numerator]
    have : (1:ℝ)+4*x^2 ≠ 0 := by positivity
    norm_cast
    field_simp
    ring
  | 1 =>
    simpa [divisor,scale,mode] using congrArg Complex.ofReal (h.central x hx)
  | n+2 =>
    simp only [divisor,scale,mode,← h.rows,denominator,numerator]
    norm_cast
    field_simp
    push_cast
    ring

end ThreeSat.Mesh
