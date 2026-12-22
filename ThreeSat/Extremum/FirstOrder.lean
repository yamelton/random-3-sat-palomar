module
public import ThreeSat.Extremum.Score
import all ThreeSat.Extremum.Score
@[expose] public section


/-! The derivative at the endpoint of the interpolation is obtained
by dominated convergence of the difference quotients. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


theorem right_max {ι : Type} {f : ι → ℝ → ℝ} {a b : ι → ℝ} (hb : Summable b)
    (h : ∀ i, HasDerivAt (f i) (a i) 0)
    (d : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∃ d : ℝ, HasDerivAt (f i) d t ∧ |d| ≤ b i)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Summable (fun i => f i t))
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ∑' i, f i t ≤ ∑' i, f i 0) :
    ∑' i, a i ≤ 0 := by
  let Q (t : ℝ) (i : ι) := (f i t-f i 0)/t
  have he (i : ι) : Tendsto (fun t => Q t i) (𝓝[>] 0) (𝓝 (a i)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp (h i)).mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
    exact Eventually.of_forall fun t => by rw [slope_def_field,sub_zero]
  have hg (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (i : ι) : ‖Q t i‖ ≤ b i := by
    have hu (x : ℝ) (hx : x ∈ Icc 0 t) :
        HasDerivAt (f i) (deriv (f i) x) x :=
      (d i x ⟨hx.1,hx.2.trans ht.2⟩).choose_spec.1.differentiableAt.hasDerivAt
    obtain ⟨s,hs,hh⟩ := exists_hasDerivAt_eq_slope (f i) (deriv (f i)) ht.1
      (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
      (fun x hx => hu x (Ioo_subset_Icc_self hx))
    obtain ⟨c,hc,hc'⟩ := d i s ⟨hs.1.le,hs.2.le.trans ht.2⟩
    rw [hc.deriv,sub_zero] at hh
    unfold Q
    rw [Real.norm_eq_abs,← hh]
    exact hc'
  have hu := tendsto_tsum_of_dominated_convergence hb he
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) hg)
  apply le_of_tendsto hu
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have ht' := Ioc_subset_Icc_self ht
  have hv := (hs t ht').hasSum.sub (hs 0 (left_mem_Icc.mpr zero_le_one)).hasSum
  rw [(hv.div_const t).tsum_eq]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm t ht')) ht.1.le

variable {E D A : Experiment} {P : Process} {r : ℝ}

theorem slope_bound (P : Process) (h : A.Calibrated) (E D : Experiment) (m : Index) :
    |slopeScore P E D A m| ≤
      4*(P.rate:ℝ)*(major A m + major (A.field P.rate) m) := by
  have hh : (A.field P.rate).Calibrated := (h.power 1).sign _
  unfold slopeScore
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(P.rate:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (rem_nn _ _)]
    exact (mul_le_of_le_one_right (rem_nn _ _) (input_bound _ _ _ _)).trans (rem_le h m)
  · rw [abs_mul,abs_of_nonneg (rem_nn _ _)]
    exact (mul_le_of_le_one_right (rem_nn _ _)
      (push_bound _ (input_bound _ _ _) _)).trans (rem_le hh m)

def Maximum (P : Process) (r : ℝ) (E : Experiment) :=
  ∀ D : Experiment, D.prior = P.data.ν → D.Calibrated →
    D.difference P.rate r ≤ E.difference P.rate r

theorem first_order (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : (P.rate:ℝ) = 3*r/2) (hm : Maximum P r E) (d : D.Calibrated)
    (hd : D.prior = P.data.ν) : ∑' m, slopeScore P E D E m ≤ 0 := by
  have he := hp.trans hd.symm
  have hs (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasSum (fun m => arc P E D m t) ((blend E D ht).difference P.rate r) :=
    (score_sum (blend_cal h d he ht) ((blend_prior he ht).trans hp) hr).congr_fun
      fun _ => arc_eq he ht P _
  have hb := ((major_sum E).add (major_sum (E.field P.rate))).mul_left (4*(P.rate:ℝ))
  apply right_max (f := arc P E D) hb _ _ (fun t ht => (hs t ht).summable)
  · intro t ht
    rw [(hs t ht).tsum_eq,(hs 0 (left_mem_Icc.mpr zero_le_one)).tsum_eq,blend_zero]
    exact hm _ ((blend_prior he ht).trans hp) (blend_cal h d he ht)
  · intro m
    simpa only [blend_zero] using slope_at h d he P m (left_mem_Icc.mpr zero_le_one)
  · intro m t ht
    refine ⟨_,slope_at h d he P m ht,?_⟩
    have hw := slope_bound P (blend_cal h d he ht) E D m
    have hu := ((Experiment.field_prior (P := P)
      ((blend_prior he ht).trans hp))).trans (Experiment.field_prior hp).symm
    rw [major_eq (blend_prior he ht),major_eq hu] at hw
    exact hw

end ThreeSat.Extremum
