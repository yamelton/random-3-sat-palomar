module
public import MeasurePort
public import OAI.Probability.DilutedSpin.PoissonCompat
public import ThreeSat.Path.Radial
import all ThreeSat.Path.Radial
@[expose] public section


/-! The possible atom at zero and the probability of a weak background field. -/

open Real MeasureTheory ProbabilityTheory Set ThreeSat.Stability ThreeSat.Tree
open scoped NNReal
noncomputable section

namespace ThreeSat.Path

theorem compound {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (r : ℝ≥0) (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Output Ω Γ}
    (ht : ∀ n, Measurable (T n)) {g : Γ → ℝ} (hg : Measurable g)
    (hi : Integrable g (mix r μ T)) {f : Ω → ℝ}
    (hf : ∀ n (x : Fin n → Ω), g (T n x) = ∏ i, f (x i)) :
    (∫ y, g y ∂mix r μ T) = exp (r*((∫ z, f z ∂μ)-1)) := by
  apply (mix_series r μ ht hg hi).unique
  rw [show (r:ℝ)*((∫ z, f z ∂μ)-1) = -(r:ℝ)+r*(∫ z, f z ∂μ) by ring,exp_add]
  rw [exp_eq_exp_ℝ]
  apply ((NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*(∫ z, f z ∂μ))).mul_left
    (NormedSpace.exp ℝ (-(r:ℝ)))).congr_fun
  intro n
  simp_rw [hf]
  rw [copies,integral_fintype_prod_eq_prod (fun _ : Fin n => f)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,poissonPMFReal,
    Real.exp_eq_exp_ℝ,mul_pow]
  ring

def absent (x : Msg) : ℝ := if x.val = 0 then 1 else 0
def empty (x : Factor) : ℝ := if x.val = 1 then 1 else 0

@[fun_prop] theorem absent_meas : Measurable absent := by
  unfold absent
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const measurable_const

@[fun_prop] theorem empty_meas : Measurable empty := by
  unfold empty
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const measurable_const

theorem absent_range (x : Msg) : absent x ∈ Icc (0:ℝ) 1 := by
  unfold absent
  split <;> constructor <;> norm_num

theorem empty_range (x : Factor) : empty x ∈ Icc (0:ℝ) 1 := by
  unfold empty
  split <;> constructor <;> norm_num

theorem absent_at (p : Pair) : absent (message p) = empty p.2 := by
  change (if p.1.val*(1-p.2.val)/Stability.norm p.1 p.2 = 0 then (1:ℝ) else 0) = _
  have he : p.1.val*(1-p.2.val)/Stability.norm p.1 p.2 = 0 ↔ p.2.val = 1 := by
    rw [div_eq_zero_iff,mul_eq_zero,sub_eq_zero]
    simpa only [(norm_pos p.1.property p.2.property).ne', p.1.2.1.ne',false_or,or_false] using
      (eq_comm (a := (1:ℝ)) (b := p.2.val))
  simp only [empty,he]

theorem empty_pack (n : ℕ) (x : Fin n → Msg) :
    empty (signOutput n x) = ∏ i, absent (x i) := by
  by_cases he : ∀ i, (x i).val = 0
  · simp [empty,signOutput,absent,he]
  push_neg at he
  obtain ⟨i,hi⟩ := he
  have hp : (signOutput n x).val < 1 := by
    have hu := Finset.prod_le_one₀ (s := Finset.univ.erase i)
      (f := fun j => 1-(x j).val) (fun j _ => sub_nonneg.mpr (x j).2.2.le)
      (fun j _ => sub_le_self _ (x j).2.1)
    change ∏ j, (1-(x j).val) < 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (sub_nonneg.mpr (x i).2.2.le) hu)
      (sub_lt_self _ ((x i).2.1.lt_of_ne hi.symm))
  rw [empty,if_neg hp.ne,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [absent,hi])]

theorem absent_strength (s : Couple) :
    absent (strength s) = 1-(1-absent s.1)*(1-absent s.2) := by
  by_cases h : s.1.val = 0 <;> by_cases k : s.2.val = 0 <;> simp [absent,strength,h,k]

variable (P : Process)

def mass := ∫ x, absent x ∂P.data.ν

theorem mass_range : mass P ∈ Icc (0:ℝ) 1 := mean_range absent_meas absent_range

theorem mass_upper : mass P ≤ 1 - 428/1000 := by
  have hm : Mean P.data.ν absent (mass P) := Mean.of_int (bounded' absent_meas absent_range)
  have he := (hm.add (P.data.means_v 1)).mono (Mean.const _ 1) (by
    intro x
    by_cases h : x.val = 0
    · simp [absent,h]
    · simpa [absent,h] using x.2.2.le)
  change mass P + P.meanX ≤ 1 at he
  linarith only [he,P.meanX_bounds.1]

theorem mass_atom :
    (∫ p, absent (message p) ∂P.data.law) = mass P := by
  exact (mean_pull message_measurable P.data.fixed
    (Mean.of_int (bounded' absent_meas absent_range))).eq

theorem mass_eq : mass P = exp (-(P.rate:ℝ)*(1-mass P)^2) := by
  have hm : Mean P.data.ν absent (mass P) := Mean.of_int (bounded' absent_meas absent_range)
  have hv := (Mean.const _ 1).sub hm
  let μ := (P.data.ν.prod P.data.ν).map strength
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map strength_meas.aemeasurable
  have hc : (∫ z, absent z ∂μ) = 1-(1-mass P)*(1-mass P) := by
    rw [show μ = _ from rfl,integral_map strength_meas.aemeasurable absent_meas.aestronglyMeasurable]
    simp_rw [absent_strength]
    exact ((Mean.const _ 1).sub (hv.prod hv)).eq
  have hi : Integrable empty (mix P.rate μ signOutput) := by
    rw [show mix P.rate μ signOutput = P.data.μ from P.signs]
    exact bounded' empty_meas empty_range
  have he := compound P.rate μ sign_meas empty_meas hi empty_pack
  rw [hc,show mix P.rate μ signOutput = P.data.μ from P.signs] at he
  have he' := mass_atom P
  simp_rw [absent_at] at he'
  rw [Data.law,avg_snd,he] at he'
  exact he'.symm.trans (congrArg exp (by ring))

end ThreeSat.Path
