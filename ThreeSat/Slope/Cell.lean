module
public import ThreeSat.Slope.Scale
import all ThreeSat.Slope.Scale
public import ThreeSat.Slope.Fixed
import all ThreeSat.Slope.Fixed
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


def Sound (g u η z : ℝ) (c : Cell) :=
  Point g u η z (cq c) (ca c) (cb c) (cv c) (ce c)

private theorem quad_general (T : Guide) {g u : ℝ} {x : Fixed} {y : Roof} {p v : ℤ}
    (a : Base u x) (b : Top g y) (h : GoodStep x y p) (hv : 0 ≤ mass v) (z : ℤ)
    (hw : HoldsUp (entry T p) (exp (lift p P)))
    (hq : lift (price T x y p) unit ∈ Icc (0:ℝ) 1)
    (hs : slope g (u+lift p P) ≤ lift (price T x y p) unit) :
    Sound g u (mass v) (lift z S) (quad T x y v z p) := by
  let ep := entry T p
  let q := price T x y p
  let e := z*(E0/S)-v*p
  refine point (e:=lift e E0) (f:=mass v * lin x.eu ep) (δ:=mass v * debt x ep)
    hq hs (a.con hw) ?_ ?_ (scale_e z v p)
      (scale_v x.eu ep v q e p)
  · rw [mul_assoc, ← mul_sub,abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left (a.due hw) hv
  change _ ≤ cb (quad T x y v z p)
  have he : cb (quad T x y v z p) = mass v*debt x ep+1/(S:ℝ) :=
    scale_b x ep v
  rw [he,add_comm]
  exact add_le_add le_rfl (scale_a x.eu ep v q e)

theorem quad_ok {g u : ℝ} {x : Fixed} {y : Roof} {p v : ℤ}
    (a : Base u x) (b : Top g y) (h : GoodStep x y p) (hv : 0 ≤ mass v) (z : ℤ) :
    Sound g u (mass v) (lift z S) (quad canonical x y v z p) :=
  quad_general canonical a b h hv z (exp_table h.1) (legal a b h) (bound a b h)

theorem mass_ok (p q : Beam) : mass (p.wt*q.wt) = eta p * eta q := by
  simp only [mass,lift,eta,Int.cast_mul,Int.cast_pow,div_mul_div_comm,sq]

theorem compute_ok {E : Experiment} {r : ℝ≥0} {t : Phase.Table}
    (ht : Tint.Accurate E.warning r t) (h : E.Calibrated) (hr : 2*(r:ℝ) ≤ 13)
    {g : ℤ} (hg : 2*(r:ℝ)*Polarized.height E.warning ≤ lift g R) (pol : Bool)
    {p q : Beam} {n m : ℕ} (hp : fits n p = true) (hq : fits m q = true)
    (zone z : ℤ) :
    Sound (level E.warning r (colS p) (colT q))
      (level (anchor E pol).warning r (colS p) (colT q))
      (eta p * eta q) (lift z S)
      (compute canonical (catalog t) (ceils t g) pol zone p q z) := by
  obtain ⟨a,b⟩ := real_bounds ht h hr hg pol hp hq
  rw [← mass_ok]
  exact quad_ok a b (goodStep a b _ _ _)
    (by rw [mass_ok]; exact mul_nonneg (eta_range hp).1.le (eta_range hq).1.le) _

end ThreeSat.Slope

