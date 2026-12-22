module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import Direct.Dilution
import all Direct.Dilution
@[expose] public section


/-! The logarithmic cost of the union of a list of independent
warnings against a fixed outside warning is bounded by the sum of costs. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat.Upper (moments row response signMoment gapMoment)
open OAI.FixedClauseThreshold (limitingCenter)

open ThreeSat ThreeSat.Tree ProbabilityTheory

def charge (b x : ℝ) := -Real.log (1-b*x)

theorem charge_bounds {b x : ℝ} (hb : b ∈ Ico (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    charge b x ∈ Icc (0:ℝ) (-Real.log (1-b)) := by
  have he := sub_pos.mpr hb.2
  have hu : 1-b ≤ 1-b*x := sub_le_sub_left (mul_le_of_le_one_right hb.1 hx.2) _
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos (he.le.trans hu)
      (sub_le_self _ (mul_nonneg hb.1 hx.1)))
  exact neg_le_neg (Real.log_le_log he hu)

theorem union_product {ι : Type*} (s : Finset ι) (x : ι → Message)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    ∏ i ∈ s, (1-b*(x i:ℝ)) ≤ 1-b*(1-∏ i ∈ s, (1-(x i:ℝ))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hn : 0 ≤ 1 - b*(x a:ℝ) :=
      sub_nonneg.mpr (mul_le_one₀ hb.2 (x a).2.1 (x a).2.2.le)
    have hu : 0 ≤ 1 - ∏ i ∈ s, (1-(x i:ℝ)) :=
      sub_nonneg.mpr (prod_le_one₀ (fun i _ => sub_nonneg.mpr (x i).2.2.le)
        (fun i _ => sub_le_self _ (x i).2.1))
    apply le_trans (mul_le_mul_of_nonneg_left ih hn)
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2)) (x a).2.1) hu]

theorem charge_union {n : ℕ} (x : Fin n → Message) {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) :
    charge b (1-(signOutput n x:ℝ)) ≤ ∑ i, charge b (x i:ℝ) := by
  have hp (i : Fin n) : 0 < 1 - b*(x i:ℝ) :=
    sub_pos.mpr (Stability.mul_mem hb (Ico_subset_Icc_self (x i).2)).2
  simp only [charge, Finset.sum_neg_distrib, neg_le_neg_iff]
  rw [← Real.log_prod (f := fun i => 1-b*(x i:ℝ)) (fun i _ => (hp i).ne')]
  exact Real.log_le_log (Finset.prod_pos fun i _ => hp i)
    (union_product univ x (Ico_subset_Icc_self hb))

theorem charge_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) {f : Ω → ℝ} (hf : Measurable f)
    (hx : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => charge b (f x)) μ :=
  bounded' (by unfold charge; fun_prop) (fun x => charge_bounds hb (hx x))

theorem charge_list (ν : Survey) (n : ℕ) {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) :
    (∫ x, charge b (1-(signOutput n x:ℝ)) ∂copies (warnings ν) n) ≤
      n * ∫ w, charge b (w:ℝ) ∂warnings ν := by
  let f (i : Fin n) (x : Fin n → Message) := charge b (x i:ℝ)
  have he (i : Fin n) :
      Mean (copies (warnings ν) n) (f i) (∫ w, charge b (w:ℝ) ∂warnings ν) := by
    refine ⟨charge_int hb (by fun_prop) (fun x => Ico_subset_Icc_self (x i).2), ?_⟩
    have hm := measurePreserving_eval (fun _ : Fin n => warnings ν) i
    exact (integral_map hm.measurable.aemeasurable
      (f:=fun w => charge b (w:ℝ)) (by apply Measurable.aestronglyMeasurable; unfold charge; fun_prop)
      ).symm.trans (by rw [copies, hm.map_eq])
  have hi : Integrable (fun x => charge b (1-(signOutput n x:ℝ))) (copies (warnings ν) n) :=
    charge_int hb (by have := sign_meas n; fun_prop)
      fun x => ⟨sub_nonneg.mpr (signOutput n x).2.2,sub_le_self _ (signOutput n x).2.1.le⟩
  apply le_trans (integral_mono hi (integrable_finset_sum univ (f:=f)
    (fun i _ => (he i).integrable)) (fun x => charge_union x hb))
  rw [integral_finset_sum _ (fun i _ => (he i).integrable)]
  simp [(he _).eq]

theorem charge_sign (ν : Survey) (a : ℝ≥0) {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) :
    (∫ U, charge b (1-(U:ℝ)) ∂signs ν a) ≤
      a * ∫ w, charge b (w:ℝ) ∂warnings ν := by
  let L := ∫ w, charge b (w:ℝ) ∂warnings ν
  have hp : HasSum (fun n => poissonPMFReal a n * L) L := by
    simpa using (Info.poisson_power a 1).mul_right L
  have hi : Integrable (fun U : Factor => charge b (1-(U:ℝ))) (signs ν a) :=
    charge_int hb (by fun_prop)
      fun x => ⟨sub_nonneg.mpr x.2.2,sub_le_self _ x.2.1.le⟩
  have hs := mix_series a (warnings ν) sign_meas (by unfold charge; fun_prop) hi
  refine poisson_compare (g:=fun _ => L) hs hp ?_ ?_
  · simp [signOutput, charge]
  intro n
  exact (charge_list ν (n+1) hb).trans_eq (by push_cast; rfl)

end Random3SAT.Direct
