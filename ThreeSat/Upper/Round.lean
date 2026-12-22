module
public import ThreeSat.Upper.FiniteTrial
import all ThreeSat.Upper.FiniteTrial
public import OAI.Probability.SATComputability.FinitePushforward
import all OAI.Probability.SATComputability.FinitePushforward
@[expose] public section


/-!
Downward rounding of a probability law on [0,1). A single finite law works
simultaneously for all the moment majorants in the clause series.
-/

open OAI.DilutedSpinGlass OAI.FixedClauseThreshold.Computability
open MeasureTheory Real Filter
open scoped Topology
noncomputable section

namespace ThreeSat.Upper
abbrev Survey := Set.Ico (0 : ℝ) 1

def index (k : ℕ) (u : Survey) : Fin (k+1) := by
  refine ⟨⌊(u : ℝ)*((k+1 : ℕ) : ℝ)⌋₊, ?_⟩
  apply (Nat.floor_lt (by exact mul_nonneg u.property.1 (by positivity))).mpr
  exact mul_lt_of_lt_one_left (by positivity) u.property.2

@[fun_prop] theorem index_measurable (k : ℕ) : Measurable (index k) := by
  let f : Survey → ℕ := fun u => ⌊(u : ℝ)*((k+1 : ℕ) : ℝ)⌋₊
  let g : ℕ → Fin (k+1) := fun j => ⟨min j k, Nat.lt_succ.mpr (min_le_right _ _)⟩
  have he : index k = g ∘ f := by
    funext x
    apply Fin.ext
    exact (min_eq_left (Nat.le_of_lt_succ (index k x).isLt)).symm
  rw [he]
  exact (measurable_of_countable g).comp (show Measurable f by unfold f; fun_prop)

def point (k : ℕ) (i : Fin (k+1)) : ℝ := (i.val : ℝ) / ((k+1 : ℕ) : ℝ)

theorem point_unit (k : ℕ) (i : Fin (k+1)) : point k i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold point
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast i.isLt.le)⟩

theorem point_le (k : ℕ) (u : Survey) : point k (index k u) ≤ u := by
  unfold point
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (mul_nonneg u.property.1 (by positivity))

theorem point_close (k : ℕ) (u : Survey) :
    (u : ℝ) - 1 / ((k+1 : ℕ) : ℝ) ≤ point k (index k u) := by
  unfold point index
  rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith [Nat.lt_floor_add_one ((u : ℝ)*((k+1 : ℕ) : ℝ))]

theorem point_limit (u : Survey) : Tendsto (fun k => point k (index k u)) atTop (𝓝 (u : ℝ)) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have he := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun k => point_close k u) (fun k => point_le k u)
  simpa only [Function.comp_def, sub_zero] using he.const_sub (u : ℝ)

variable (μ : Measure Survey) [IsProbabilityMeasure μ]

def grid (k : ℕ) : Trial (Fin (k+1)) where
  law := finitePushforward μ (index k) (index_measurable k)
  x := point k
  unit := point_unit k

def moments (μ : Measure Survey) (h : ℕ) := ∫ u, (u : ℝ)^h ∂μ

theorem grid_moment (k h : ℕ) :
    (grid μ k).moment h = ∫ u, (point k (index k u))^h ∂μ :=
  finitePushforward_expect μ (index k) (index_measurable k) (fun i => (point k i)^h)

theorem survey_integrable (h : ℕ) : Integrable (fun u : Survey => (u : ℝ)^h) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  apply ae_of_all
  intro u
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg u.property.1 _)]
  exact pow_le_one₀ u.property.1 u.property.2.le

theorem grid_integrable (k h : ℕ) :
    Integrable (fun u : Survey => (point k (index k u))^h) μ := by
  apply bounded_finite_observable μ (index k) (index_measurable k) (fun i => (point k i)^h)

theorem grid_dominated (k h : ℕ) : (grid μ k).moment h ≤ moments μ h := by
  rw [grid_moment, moments]
  refine integral_mono (grid_integrable μ k h) (survey_integrable μ h) ?_
  exact fun u => pow_le_pow_left₀ (point_unit _ _).1 (point_le k u) h

theorem moment_limit (h : ℕ) : Tendsto (fun k => (grid μ k).moment h) atTop (𝓝 (moments μ h)) := by
  simp_rw [grid_moment, moments]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun k => (grid_integrable μ k h).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    apply ae_of_all
    intro u
    have hu := point_unit k (index k u)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu.1 _)]
    exact pow_le_one₀ hu.1 hu.2
  · exact ae_of_all _ (fun u => (point_limit u).pow h)

end ThreeSat.Upper
