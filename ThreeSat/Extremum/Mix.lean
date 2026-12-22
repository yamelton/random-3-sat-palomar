module
public import ThreeSat.Extremum.Adjoint
import all ThreeSat.Extremum.Adjoint
public import ThreeSat.Thin.Derivative
import all ThreeSat.Thin.Derivative
@[expose] public section


/-! Convex interpolation of two experiments with the same prior. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


open scoped ENNReal
variable {E D : Experiment} {t : ℝ}

def blend (E D : Experiment) (ht : t ∈ Icc (0:ℝ) 1) : Experiment where
  law := ENNReal.ofReal (1-t) • E.law + ENNReal.ofReal t • D.law
  prob := by
    constructor
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel,ENNReal.ofReal_one]
  finite := (E.finite.smul_measure ENNReal.ofReal_ne_top).add_measure
    (D.finite.smul_measure ENNReal.ofReal_ne_top)

theorem blend_c (E D : Experiment) (ht : t ∈ Icc (0:ℝ) 1) :
    (blend E D ht).c = Thin.line E.c D.c t := by
  funext n l
  have he := (E.c_mean n l).integrable
  have hd := (D.c_mean n l).integrable
  simp only [Experiment.c,blend,Thin.line]
  rw [integral_add_measure (he.smul_measure ENNReal.ofReal_ne_top)
    (hd.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),ENNReal.toReal_ofReal ht.1,smul_eq_mul,smul_eq_mul]

theorem blend_prior (hp : E.prior = D.prior) (ht : t ∈ Icc (0:ℝ) 1) :
    (blend E D ht).prior = E.prior := by
  apply msg_ext
  intro l
  change (blend E D ht).b l = E.b l
  rw [← Experiment.c_zero,blend_c,Thin.line,Experiment.c_zero,Experiment.c_zero,Experiment.b,
    Experiment.b,hp]
  ring

theorem blend_cal (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (ht : t ∈ Icc (0:ℝ) 1) : (blend E D ht).Calibrated := by
  intro l
  rw [blend_c,Thin.line,Experiment.b,blend_prior hp ht,h,d,Experiment.b,Experiment.b,hp]
  ring

theorem blend_zero (E D : Experiment) :
    blend E D (left_mem_Icc.mpr zero_le_one) = E := by
  cases E
  simp [blend]

def turn (E D : Experiment) (m : Index) := D.c (m.1+2) m.2 - E.c (m.1+2) m.2
def input (E D A : Experiment) (m : Index) := A.c (m.1+2) m.2 * turn E D m

theorem turn_bound (E D : Experiment) (m : Index) : |turn E D m| ≤ 1 := by
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (E.c_range _ _).1).trans (D.c_range _ _).2,
    (sub_le_self _ (D.c_range _ _).1).trans (E.c_range _ _).2⟩

theorem input_bound (E D A : Experiment) (m : Index) : |input E D A m| ≤ 1 := by
  rw [input,abs_mul,abs_of_nonneg (A.c_range _ _).1]
  exact mul_le_one₀ (A.c_range _ _).2 (abs_nonneg _) (turn_bound _ _ _)

def rowPath (E D : Experiment) (s : ℝ) : Array2 :=
  fun i j => Thin.line E.c D.c s i j ^ 2

theorem rowPath_eq (E D : Experiment) (ht : t ∈ Icc (0:ℝ) 1) :
    rowPath E D t = (blend E D ht).warning.c := by
  funext n l
  rw [Experiment.warning_c,blend_c]; rfl

theorem rowPath_deriv (E D : Experiment) (ht : t ∈ Icc (0:ℝ) 1) (i j : ℕ) :
    HasDerivAt (fun s => rowPath E D s i j)
      (2*(((blend E D ht).product D).c i j - ((blend E D ht).product E).c i j)) t := by
  rw [Experiment.product_c,Experiment.product_c,blend_c]
  have ha := ((hasDerivAt_id' t).const_sub 1).mul_const (E.c i j)
  have hb := (hasDerivAt_id' t).mul_const (D.c i j)
  convert! (ha.add hb).pow 2 using 1
  norm_num [Thin.line]
  ring

end ThreeSat.Extremum

