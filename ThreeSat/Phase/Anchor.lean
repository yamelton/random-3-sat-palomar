module
public import ThreeSat.Phase.Budget
import all ThreeSat.Phase.Budget
@[expose] public section


/-! Identification of the table with the diagonal experiment and
with the zero-frequency upper bounds. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Phase

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024


open ThreeSat.Blind ThreeSat.Mesh

variable (E : Experiment) (r : ℝ≥0)

theorem diagonal (s : Front) (t : Rear) :
    level (diag E) r s t = value E.prior r (s.val+t.val) := by
  rw [level,value]
  congr 2
  have hw : (out (diag E) s t).re = ∫ p, (character s t p).re ∂(diag E).law :=
    (integral_re (char_int (diag E) s t)).symm
  rw [hw,readout,Experiment.prior]
  dsimp only [Blind.diag]
  erw [integral_map reset_m.aemeasurable (Measurable.aestronglyMeasurable (Complex.continuous_re.measurable.comp (char_meas s t))),
    integral_map measurable_fst.aemeasurable
      (Measurable.aestronglyMeasurable (by unfold probe wave; fun_prop))]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change (wave _ (pre p)*wave _ (pre p)).re = (wave _ (pre p)).re
  simp only [wave_exp (pre_ok p).1,mul_add,Complex.exp_add]

theorem real_val (q : ℝ) :
    value E.prior r (q:ℂ) = ceiling E r q := by
  have he (p : Msg) : probe q (1-p.val) = (1-p.val)^q := by
    rw [probe,wave,← Complex.ofReal_cpow (sub_nonneg.mpr p.2.2.le),Complex.ofReal_re]
  simp only [value,readout,he,Analytic.ceiling,priorPower]

theorem zero_val (N j : ℕ) :
    value E.prior r (arg N j 0) = ceiling E r (j/2) := by
  rw [show arg N j 0 = (↑((j:ℝ)/2):ℂ) by
    apply Complex.ext <;> simp only [arg,Complex.ofReal_re,Complex.ofReal_im,Nat.cast_zero,zero_div]]
  exact real_val _ _ _

theorem flip {w z : ℂ} (h : w.re = z.re) (k : |w.im| = |z.im|) :
    value E.prior r w = value E.prior r z := by
  have he (p : Msg) : probe w (1-p.val) = probe z (1-p.val) := by
    have hu := sub_pos.mpr p.2.2
    rw [probe,probe,wave_exp hu,wave_exp hu,Complex.exp_re,Complex.exp_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.im_ofReal_mul,h]
    rcases abs_eq_abs.mp k with hh|hh
    · rw [hh]
    rw [hh,mul_neg,Real.cos_neg]
  simp only [value,readout,he]

def plus (p q : Pick) := (1+p.2+q.2).natAbs * 2

theorem axis {N : ℕ} (p q : Pick) :
    level (diag E) r (rowS N p) (rowT N q) =
      value E.prior r (arg N (p.1+q.1) (plus p q)) := by
  rw [diagonal]
  apply flip
  · simp only [rowS,rowT,Spectrum.root,Spectrum.tail,Spectrum.node,Complex.add_re,arg]
    push_cast; ring
  change |abscissa N p.2 + abscissa N q.2| = |((plus p q:ℕ):ℝ)/(2*N)|
  rw [abscissa,abscissa,← add_div,abs_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ 2*(N:ℝ)),abs_of_nonneg (a:=((plus p q:ℕ):ℝ)) (by positivity),plus]
  have hx (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [Nat.cast_mul,hx]
  push_cast
  rw [show 1/2+(p.2:ℝ)+(1/2+q.2)=1+p.2+q.2 by ring]
  ring

theorem ceiling_bound {w : ℂ} (hw : -1/2 ≤ w.re) :
    value E.prior r w ≤ ceiling E r w.re := by
  have hh := prior_wave E ⟨w,hw⟩
  have hx : Integrable (fun p : Msg => (1-p.val)^w.re) E.prior := by
    simpa only [wave,fun p : Msg => Complex.norm_cpow_eq_rpow_re_of_pos
      (sub_pos.mpr p.2.2)] using hh.norm
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*(r:ℝ))
  refine sub_le_sub_right ?_ _ 
  exact integral_mono hh.re hx fun p => (Complex.re_le_norm _).trans_eq
    (Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr p.2.2) _)

end ThreeSat.Phase
