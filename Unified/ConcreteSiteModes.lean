module
public import Unified.ConcreteSiteBatch
import all Unified.ConcreteSiteBatch
public import Unified.InversionProofPoleSum
import all Unified.InversionProofPoleSum
@[expose] public section


/-! The Fourier modes of a survival pair. The transform is real by sign
symmetry and multiplicative on independent lists. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal
open Stationarity.PoissonMix.Inversion
open scoped ComplexConjugate

def degree (i : Point) : ℂ := (i.1 : ℂ)/2 + ↑i.2 * Complex.I
def character (z : Square) (i : Point) := atom (degree i) z.1 z.2
def deficit (z : Square) (i : Point) : ℝ := 1 - (character z i).re

@[fun_prop] theorem degree_m : Measurable degree := by unfold degree; fun_prop

theorem char_joint : Measurable (Function.uncurry character) := by
  unfold Function.uncurry character atom
  apply Measurable.mul
  · fun_prop
  · exact Complex.continuous_conj.measurable.comp (by fun_prop)

theorem deficit_joint : Measurable (Function.uncurry deficit) :=
  measurable_const.sub (Complex.continuous_re.measurable.comp char_joint)

theorem char_m (i : Point) : Measurable (fun z => character z i) :=
  char_joint.comp (measurable_id.prodMk measurable_const)

theorem deficit_m (z : Square) : Measurable (deficit z) := by
  unfold deficit character
  exact measurable_const.sub
    (Complex.continuous_re.measurable.comp ((atom_m z.1 z.2).comp degree_m))

theorem char_bound {z : Square} (ha : 0 < (z.1:ℝ)) (hb : 0 < (z.2:ℝ)) (i : Point) :
    ‖character z i‖ ≤ 1 := by
  have hp : 0 ≤ (degree i).re := by simp [degree]; positivity
  rw [character,atom,norm_mul,RCLike.norm_conj,
    Complex.norm_cpow_eq_rpow_re_of_pos ha,Complex.norm_cpow_eq_rpow_re_of_pos hb]
  exact mul_le_one₀ (Real.rpow_le_one ha.le z.1.2.2 hp)
    (Real.rpow_nonneg hb.le _) (Real.rpow_le_one hb.le z.2.2.2 hp)

theorem deficit_nn {z : Square} (ha : 0 < (z.1:ℝ)) (hb : 0 < (z.2:ℝ)) (i : Point) :
    0 ≤ deficit z i :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (char_bound ha hb i))

theorem char_mul (x y : Square) (i : Point) :
    character (pairProduct (x,y)) i = character x i * character y i := by
  simp only [character,atom,pairProduct,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg x.1.2.1 y.1.2.1,
    Complex.mul_cpow_ofReal_nonneg x.2.2.1 y.2.2.1,map_mul]
  ring

theorem char_swap (x : Square) (i : Point) :
    character x.swap i = conj (character x i) := by
  simp [character,atom,mul_comm]

namespace Batch
variable (A B : Batch)

def transform (i : Point) := ∫ z, (character z i).re ∂(A.law : Measure Square)

theorem transform_m : Measurable A.transform :=
  (Complex.continuous_re.measurable.comp char_joint).stronglyMeasurable.integral_prod_left'.measurable

theorem char_int (i : Point) : Integrable (fun z => character z i) (A.law : Measure Square) := by
  apply (integrable_const 1).mono' (char_m i).aestronglyMeasurable
  filter_upwards [A.left_safe,A.safe] with z h k
  exact char_bound h k i

theorem transform_bound (i : Point) : |A.transform i| ≤ 1 := by
  have e : (A.law : Measure Square).real univ = 1 := by simp
  have h : ∀ᵐ z ∂(A.law : Measure Square), ‖(character z i).re‖ ≤ 1 := by
    filter_upwards [A.left_safe,A.safe] with z ha hb
    exact (Complex.abs_re_le_norm _).trans (char_bound ha hb i)
  simpa only [e,one_mul,mul_one,Real.norm_eq_abs,transform] using
    norm_integral_le_of_norm_le_const h

theorem char_integral (i : Point) :
    (∫ z, character z i ∂(A.law : Measure Square)) = ↑(A.transform i) := by
  have e : conj (∫ z, character z i ∂(A.law : Measure Square)) =
      (∫ z, character z i ∂(A.law : Measure Square)) := by
    rw [← integral_conj]
    conv_rhs => rw [← A.symm,integral_map measurable_swap.aemeasurable
      (char_m i).aestronglyMeasurable]
    simp_rw [char_swap]
  have hr : A.transform i = (∫ z, character z i ∂(A.law : Measure Square)).re :=
    integral_re (A.char_int i)
  rw [hr]
  exact (Complex.conj_eq_iff_re.mp e).symm

theorem transform_append (i : Point) :
    (A.append B).transform i = A.transform i * B.transform i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← char_integral,← char_integral,← char_integral]
  change (∫ z, character z i ∂(mulLaw A.law B.law : Measure Square)) = _
  rw [mulLaw_measure,integral_map measurable_pairProduct.aemeasurable
    (char_m i).aestronglyMeasurable,← integral_prod_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => char_mul _ _ _)

theorem transform_copies (n : ℕ) (i : Point) :
    (A.copies n).transform i = A.transform i ^ n := by
  induction n with
  | zero => simp [copies,start,transform,character,atom]
  | succ n ih => rw [copies,transform_append,ih,pow_succ]

theorem transform_table (n l : ℕ) (i : Point) :
    (A.table B n l).transform i = A.transform i ^ n * B.transform i ^ l := by
  rw [table,transform_append,transform_copies,transform_copies]

end Batch
end Unified.ConcreteSite
