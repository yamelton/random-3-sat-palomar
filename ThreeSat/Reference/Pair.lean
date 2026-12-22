module
public import MeasurePort
public import ThreeSat.Reference.Double
import all ThreeSat.Reference.Double
@[expose] public section


/-! One uniform error for all updated moments, and an error for the
site logarithm in terms of just the first absolute log moment. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability
noncomputable section

def output (μ : Measure Factor) := (μ.prod μ).map message

instance output_prob {μ : Measure Factor} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (output μ) := Measure.isProbabilityMeasure_map message_measurable.aemeasurable

variable {μ : Measure Factor} [IsProbabilityMeasure μ] {Q : Rule} {e : ℝ}

theorem moment_error (h : Good Q) (hc : Accurate μ Q e) (he : 0 ≤ e) (n : ℕ) :
    |moment (output μ) n - twice Q (fun x y => root x y^n)| ≤ 2*e := by
  have hi := int_pow (μ:=μ.prod μ) U_measurable (fun z => Ico_subset_Icc_self (legal z).first) n
  have hh := double_error (f:=fun a b => root a b^n) (b:=fun _ => 1) h hc he hi
    (fun _ hz => power_left hz n) (fun _ hz => power_right hz n)
    (fun _ _ => zero_lt_one) (Mean.const μ 1) (C:=1) (fun _ _ => le_rfl)
  rw [moment,output,integral_map message_measurable.aemeasurable
    (show Measurable (fun x : Msg => (x:ℝ)^n) by fun_prop).aestronglyMeasurable]
  rw [show 2*e = e*1+e*1 by ring]
  exact hh

def site (μ : Measure Factor) := ∫ z : Pair, cost z.1 z.2 ∂μ.prod μ
def SmallLog (μ : Measure Factor) : Prop :=
  Integrable (fun x : Factor => -log (x:ℝ)) μ ∧ (∫ x : Factor, -log (x:ℝ) ∂μ) ≤ 35

theorem site_error (h : Good Q) (hc : Accurate μ Q e) (he : 0 ≤ e) (hs : SmallLog μ) :
    |site μ-twice Q cost| ≤ 105*e := by
  have hb := (Mean.const μ 5).add (Mean.of_int hs.1)
  have heq (x : Factor) : 5 + -log (x:ℝ) = control x := by rw [control,sub_eq_add_neg]
  simp_rw [heq] at hb
  have hi : Integrable (fun z : Pair => cost z.1 z.2) (μ.prod μ) :=
    (hb.snd μ).integrable.mono'
      (show Measurable (fun z : Pair => cost z.1 z.2) by unfold cost Stability.norm; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]
                               exact (log_left z.2.2).bound (Ioc_subset_Icc_self z.1.2))
  refine (double_error (b:=control) h hc he hi (fun _ => log_left)
    (fun _ => log_right) (fun _ => control_pos) hb (C:=65) (fun _ hp => h.control hp)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs.2 he]

end
end ThreeSat.Reference

