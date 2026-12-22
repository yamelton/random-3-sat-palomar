module
public import ThreeSat.Slope.Line
import all ThreeSat.Slope.Line
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint


structure Point (g u η z Q A B V e : ℝ) : Prop where
  dom : Q ∈ Icc (0:ℝ) 1
  nonneg : 0 ≤ B
  cost (d : ℝ) (hd : η*(g-u) = z+d) :
    η^2 * gap g u ≤ V + A*d + Q*d^2/2 + B*|e| + B*|d|

theorem gap_split (g u p : ℝ) :
    gap g u = gap (u+p) u + exp u*(exp p-1)*(g-u-p) + slope g (u+p)*(g-u-p)^2/2 := by
  rw [sub_sub, ← gap_slope]
  simp only [gap,exp_add]
  ring

theorem point {g u η z Q A B V e p c f δ : ℝ}
    (hq : Q ∈ Icc (0:ℝ) 1) (hs : slope g (u+p) ≤ Q)
    (hc : gap (u+p) u ≤ c) (hf : |η * exp u*(exp p-1)-f| ≤ δ)
    (ha : |f+Q*e-A| + δ ≤ B) (he : e=z-η*p)
    (hv : V = η^2*c + (f+Q*e/2)*e) :
    Point g u η z Q A B V e := by
  let t := η*exp u*(exp p-1)
  have he' : |t-f| ≤ B := hf.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans ha)
  have ha' : |t+Q*e-A| ≤ B := by
    rw [show t+Q*e-A = (f+Q*e-A) + (t-f) by ring]
    exact (abs_add_le ..).trans ((add_le_add le_rfl hf).trans ha)
  refine ⟨hq,(abs_nonneg _).trans he',?_⟩
  intro d hd
  have hw : η*(g-u-p) = e+d := by rw [he,mul_sub η (g-u),hd]; ring
  calc
    _ ≤ η^2 * (c + exp u*(exp p-1)*(g-u-p) + Q*(g-u-p)^2/2) := by
        rw [gap_split g u p]
        gcongr
    _ = η^2*c + t*(η*(g-u-p)) + Q*(η*(g-u-p))^2/2 := by unfold t; ring
    _ = V + A*d + Q*d^2/2 + (t-f)*e + (t+Q*e-A)*d := by rw [hw,hv]; ring
    _ ≤ _ := by
      have hh {a b : ℝ} (h : |a| ≤ B) : a*b ≤ B*|b| :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
      exact add_le_add (add_le_add le_rfl (hh he')) (hh ha')

end ThreeSat.Slope

