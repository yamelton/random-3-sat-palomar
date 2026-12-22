module
public import ThreeSat.Curvature.Moments
import all ThreeSat.Curvature.Moments
public import ThreeSat.Split.Payment
import all ThreeSat.Split.Payment
@[expose] public section


/-! The effective cost is increasing in both of its arguments.
We can stop both indices at the edge of a finite rectangle. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)


open ThreeSat.Blind ThreeSat.Split ThreeSat.Binomial

def cover (b d x c : ℝ) : Prop := b * 3*(c+x)^2 ≤ 4*d*(x+2*c)

theorem cover.mono {b B d D x X c v : ℝ} (h : cover B d X v)
    (hb : 0 ≤ b) (hb' : b ≤ B) (hd : d ≤ D) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hx' : x ≤ X) (hc' : c ≤ v) : cover b D x c := by
  have hn := hx.trans hx'
  have hu := hc.trans hc'
  have h₁ : (c+x)^2*(X+2*v) ≤ (v+X)^2*(x+2*c) := by
    have hh : 0 ≤ (v-c)*((v+c)*x+2*v*c) := mul_nonneg (sub_nonneg.mpr hc') (by positivity)
    have he : 0 ≤ (X-x)*(x*X+2*v*(x+X)+3*v^2) := mul_nonneg (sub_nonneg.mpr hx') (by positivity)
    by_cases hw : x+2*v=0
    · have h₀ : v=0 := by linarith
      have h₁ : c=0 := by linarith
      have h₂ : x=0 := by linarith
      simp [h₀,h₁,h₂]
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (by positivity) (Ne.symm hw))
    linarith only [mul_nonneg hh (show 0 ≤ X+2*v by positivity),
      mul_nonneg he (show 0 ≤ x+2*c by positivity)]
  by_cases he : X+2*v=0
  · have hh : c=0 := by linarith
    have hw : x=0 := by linarith
    simp [cover,hh,hw]
  unfold cover at h ⊢
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (by positivity) (Ne.symm he))
  have ha := mul_le_mul_of_nonneg_right h (show 0 ≤ x+2*c by positivity)
  have he := mul_le_mul_of_nonneg_right hb' (show 0 ≤ 3*(v+X)^2*(x+2*c) by positivity)
  have hf := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4*(x+2*c)*(X+2*v) by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ hb,ha,he,hf]

end ThreeSat.Curvature

