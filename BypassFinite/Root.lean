module
public import BypassFinite.Data
import all BypassFinite.Data
@[expose] public section


/-! A six-term polynomial and a geometric tail bound. Calibration and
five lower prior moments charge the integrated remainder by at most .021. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open ThreeSat.Tree (Process)
open ThreeSat.Coordinate ThreeSat.Polarized
noncomputable section

namespace BypassFinite

def poly (v : ℝ) : ℝ := (256+128*v+96*v^2+80*v^3+70*v^4+63*v^5)/256

theorem poly_sum (v : ℝ) :
    (∑ j ∈ range 6, qc j * v^j) = poly v := by
  norm_num [Finset.sum_range_succ,qc,qNum,poly]
  ring

theorem poly_nn {v : ℝ} (hv : 0 ≤ v) : 0 ≤ poly v := by unfold poly; positivity

theorem poly_below {v : ℝ} (hv : 0 ≤ v) : (poly v)^2 * (1-v) ≤ 1 := by
  unfold poly
  linarith only [pow_nonneg hv 6,pow_nonneg hv 7,pow_nonneg hv 8,
    pow_nonneg hv 9,pow_nonneg hv 10,pow_nonneg hv 11]

theorem poly_above {v : ℝ} (hv : 0 ≤ v) :
    1-v ≤ (poly v * (1-v)+231/1024*v^6)^2 := by
  unfold poly
  linarith only [pow_nonneg hv 7,pow_nonneg hv 8,pow_nonneg hv 9,
    pow_nonneg hv 10,pow_nonneg hv 11,pow_nonneg hv 12]

theorem root_sandwich (p : Point) :
    0 ≤ rootWeight p-poly (x p) ∧
    rootWeight p-poly (x p) ≤ 231/1024*x p^5*xGap p := by
  have hv := (xr p).1
  have hp := xp p
  have hw : 0 ≤ rootWeight p := sqrt_nonneg _
  have hx : rootWeight p ^ 2 * (1 - x p) = 1 := by
    rw [rootWeight,sq_sqrt (xg p).le,xGap,inv_mul_cancel₀ hp.ne']
  constructor
  · apply sub_nonneg.mpr
    apply (sq_le_sq₀ (poly_nn hv) hw).mp
    exact (mul_le_mul_iff_left₀ hp).mp ((poly_below hv).trans_eq hx.symm)
  · have hh : rootWeight p * (1-x p) ≤ poly (x p) * (1-x p) + 231/1024*x p^6 := by
      apply (sq_le_sq₀ (mul_nonneg hw hp.le)
        (add_nonneg (mul_nonneg (poly_nn hv) hp.le) (by positivity))).mp
      rw [mul_pow,sq (1-x p),← mul_assoc,hx,one_mul]
      exact poly_above hv
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [xGap,mul_assoc _ (1-x p)⁻¹,inv_mul_cancel₀ hp.ne',mul_one,sub_mul]
    have he : x p ^ 6 ≤ x p ^ 5 :=
      pow_le_pow_of_le_one hv (xr p).2.le (by decide)
    linarith only [hh,he]

def tail (p : Point) := X p * x p^5 * xGap p

def tailMean (W : Experiment) := inv W - 1 - ∑ j ∈ range 5, W.c 1 j

theorem tail_mean {W : Experiment} (h : W.Calibrated) :
    Mean W.law tail (tailMean W) := by
  have hh : Mean W.law (fun p => (X p-x p)*xGap p) 0 :=
    Coordinate.general h (f:=fun a => (1-a.val)⁻¹) (by fun_prop) W.finite
  have hs := Mean.finite_sum (range 5) (fun j _ => W.c_mean 1 j)
  refine ((((Mean.of_int W.finite).sub (Mean.const W.law 1)).add hh).sub hs).congr ?_
    (by unfold tailMean inv; ring)
  intro p
  simp only [tail,Finset.sum_range_succ,Info.mixed,xGap]
  field_simp [(xp p).ne']
  ring

theorem root_mass_mean {W : Experiment} (h : W.Calibrated) :
    Mean W.law (fun p => X p * rootWeight p) (mass W) := by
  have hh : Mean W.law (fun p => (X p-x p)*rootWeight p) 0 :=
    Coordinate.general h (f:=fun a => √((1-a.val)⁻¹)) (by fun_prop) (root_int W)
  exact ((mass_mean W).add hh).congr (fun _ => by ring) (add_zero _)

theorem tail_cap {P : Process} [P.data.Bounds] {E : Experiment}
    (hp : E.prior = P.data.ν) (h : E.Calibrated) (hiw : inv E.warning ≤ 142/100) :
    231/1024 * tailMean E.warning ≤ 21/1000 := by
  have hm : (∑ j ∈ range 5, (lo (j+1):ℝ)^2) ≤ ∑ j ∈ range 5, E.warning.c 1 j := by
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    rw [Experiment.warning_c,h j,Experiment.b,hp]
    have hpos : 0 ≤ (lo (j+1):ℝ) := by interval_cases j <;> norm_num [lo,panel]
    exact pow_le_pow_left₀ hpos (P.data.caps (j+1) (by omega) (by omega)).1 _
  have ht : (328/1000:ℝ) ≤ ∑ j ∈ range 5, (lo (j+1):ℝ)^2 := by
    norm_num [Finset.sum_range_succ,lo,panel]
  unfold tailMean
  linarith only [hiw,ht,hm]

#print axioms root_sandwich
#print axioms tail_cap
end BypassFinite
