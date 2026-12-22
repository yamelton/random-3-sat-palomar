module
public import SPAnalysis.OrbitTaylor
import all SPAnalysis.OrbitTaylor
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
@[expose] public section


namespace SPA.Global

/-- The shared 24 coordinates and the density are linearized together.
Every other displacement enters the remainder. -/
theorem damping_linearization {b z p c q h o u P R K E M U V : ℝ}
    (base : b=q*c) (actual : z=(q+u)*(c+h+o))
    (pn : 0≤p) (UM : |u|≤U) (radius : |z-b|≤R)
    (topB : Real.exp b≤K) (topZ : Real.exp z≤K)
    (pt : |Real.exp b-p|≤E) (mixed : |q*o+u*(h+o)|≤M) (den : |c*p-P|≤V) :
    |Real.exp z-(p+p*q*h+u*P)|≤ E*(1+R)+K*R^2/2+p*M+U*V := by
  let t := Real.exp z-Real.exp b*(1+(z-b))
  let a := (Real.exp b-p)*(1+(z-b))
  let d := p*(q*o+u*(h+o))
  let s := u*(c*p-P)
  have ident : Real.exp z-(p+p*q*h+u*P)=t+a+d+s := by
    dsimp only [t,a,d,s]; rw [actual,base]; ring
  have tr := exp_linear_error topB topZ radius
  have oneR : |1+(z-b)|≤1+R := (abs_add_le 1 (z-b)).trans (by simpa using add_le_add_right radius 1)
  have am : |a|≤ E*(1+R) := by
    rw [show |a|=|Real.exp b-p| * |1+(z-b)| by simp only [a,abs_mul]]
    exact mul_le_mul pt oneR (abs_nonneg _) ((abs_nonneg _).trans pt)
  have dm : |d|≤p*M := by dsimp only [d]; rw [abs_mul,abs_of_nonneg pn]; exact mul_le_mul_of_nonneg_left mixed pn
  have sm : |s|≤U*V := by dsimp only [s]; rw [abs_mul]; exact mul_le_mul UM den (abs_nonneg _) ((abs_nonneg _).trans UM)
  rw [ident]
  have h1 := abs_add_le t a
  have h2 := abs_add_le (t+a) d
  have h3 := abs_add_le (t+a+d) s
  change |t|≤_ at tr
  linarith only [h1,h2,h3,tr,am,dm,sm]

end SPA.Global
