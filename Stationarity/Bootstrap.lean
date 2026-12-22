module
public import Stationarity.LogSeries
import all Stationarity.LogSeries
public import Stationarity.Ratio
import all Stationarity.Ratio
public import Stationarity.LogBound
import all Stationarity.LogBound
@[expose] public section


/-!
Symbolic version of the row tests. A certificate consists only of upper
bounds on one-dimensional series, the initial moment bounds, and margins.
The number of permitted refinements is arbitrary. No check of a numerical
constant, table or data file is made in this development.
-/

open Set MeasureTheory
noncomputable section
namespace Stationarity
namespace LogBound

def tightened (a U : Index → ℝ) (Y : ℝ) (i : Index) :=
  min (U i) (a i + logGamma (i.1+2)*Y)

def Rows (r T H : ℝ) (b : ℕ → ℝ) (f a U : Index → ℝ) (Y : ℝ) : Prop :=
  ∃ R < 1, (∀ m : ℕ, ∃ B ≤ R, HasSum (fun l => upperRow r T b f a U (m,l)) B) ∧
    T * H / (1-R) ≤ Y

inductive Steps (r T H : ℝ) (b : ℕ → ℝ) (f a U : Index → ℝ) : ℝ → Prop
  | start {Y} (row : Rows r T H b f a U Y) : Steps r T H b f a U Y
  | refine {X Y} (prev : Steps r T H b f a U X)
      (row : Rows r T H b f a (tightened a U X) Y) : Steps r T H b f a U Y

variable {ρ : ProbabilityMeasure UnitI} {Q : Law} {r T H Y Δ δ : ℝ} {U f : Index → ℝ}
local notation "a₀" => moment (silent ρ)
local notation "c₀" => moment Q
local notation "b₀" => priorPower Q
local notation "P₀" => (Q : Measure Square)
local notation "J₀" => logIncrease P₀

theorem gamma_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ logGamma n := by
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact le_trans (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr hh)) (pow_nonneg zero_le_one _)) (sq_nonneg _))
    (logGamma_bound hn 1 ⟨zero_le_one,le_rfl⟩)

theorem prior_power_pos (h1 : 0 < priorPower Q 1) (n : ℕ) :
    0 < priorPower Q n := by
  by_contra! h
  have he : (∫ p : Square, (p.1:ℝ)^n ∂P₀) = 0 := by
    rw [priorPower_integral]
    exact le_antisymm h (mixedMoment_mem_unit P₀ 0 n).1
  have hn := (integral_eq_zero_iff_of_nonneg
    (fun p => pow_nonneg p.1.property.1 n) (priorPower_int Q n)).mp he
  have hz : priorPower Q 1 = 0 := by
    rw [← priorPower_integral]
    apply integral_eq_zero_of_ae
    filter_upwards [hn] with p hp
    rw [pow_one]
    exact Classical.byContradiction fun hne => pow_ne_zero n hne hp
  exact h1.ne' hz

theorem bounds_of_steps (hQ : Q ∈ admissible ρ)
    (ht : ∀ᵐ p ∂P₀, (p.1:ℝ) < 1) (hy : ∀ᵐ p ∂P₀, (p.2:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1:ℝ))⁻¹) P₀)
    (hl : Integrable (fun p : Square => logCost p.2) P₀)
    (P : Comparison 2 r momentWeight a₀ c₀ a₀ Δ) (hf : FinalSlope P)
    (D : SpectralData P.site)
    (hlog : HasSum (correction r a₀ c₀ b₀) (J₀ - (P.site.value 1 - P.site.value 0)))
    (hH : HasSum (fun i => momentWeight i * f i * changes a₀ c₀ i) H)
    (hr : 0 < r) (hu : ∀ i, c₀ i ≤ U i)
    (steps : Steps r T H b₀ f a₀ U Y) :
    J₀ ≤ Y ∧ ∀ i, c₀ i - a₀ i ≤ logGamma (i.1+2)*Y := by
  have hgap (i : Index) := log_moment_bound hQ.2 ht hy hi hl
    (show 2 ≤ i.1+2 by omega) i.2 (logGamma_bound (by omega))
  have hJ : HasSum (Jrow a₀ c₀) J₀ := by
    apply (logIncrease_series hQ.2 ht hy hi hl).congr_fun
    intro m
    rw [Jrow,silent_difference hQ]
  have hac (i : Index) : a₀ i ≤ c₀ i := by
    rw [← sub_nonneg, silent_difference hQ]
    exact (hgap i).1
  have he (i : Index) : c₀ i - a₀ i ≤ c₀ (i.1,0) - a₀ (i.1,0) := by
    rw [silent_difference hQ,silent_difference hQ]
    exact (hgap i).2.1
  have bound {V : Index → ℝ} {B : ℝ} (hv : ∀ i, c₀ i ≤ V i)
      (hrow : Rows r T H b₀ f a₀ V B) : J₀ ≤ B := by
    obtain ⟨R,hR,hs,hB⟩ := hrow
    exact (bootstrap P hf D hlog hH hr (fun i => (moment_unit _ i).1)
      hac hv he hJ hs hR).trans hB
  have tighten {B : ℝ} (hB : J₀ ≤ B) (i : Index) :
      c₀ i - a₀ i ≤ logGamma (i.1+2)*B := by
    rw [silent_difference hQ]
    exact (hgap i).2.1.trans ((hgap i).2.2.trans
      (mul_le_mul_of_nonneg_left hB (gamma_nonneg (by omega))))
  suffices h : J₀ ≤ Y from ⟨h,tighten h⟩
  induction steps with
  | start row => exact bound hu row
  | refine _ row ih =>
    exact bound (fun i => le_min (hu i) (by linarith only [tighten ih i])) row

/-- The order-two row uses its direct cap, all higher orders use the
prior moment ratio. The resulting bound is exactly the one needed by
the Hilbert space comparison. -/
theorem cap_of_bounds (hQ : Q ∈ admissible ρ) (h1 : 0 < priorPower Q 1)
    (hm : ∀ i : Index, c₀ i - a₀ i ≤ logGamma (i.1+2)*Y)
    (hsmall : c₀ (0,0) - a₀ (0,0) < 4*δ)
    (hbig : ∀ m : ℕ, 0 < m →
      logGamma (m+2)*Y*(1-b₀ (m+2)/b₀ 1) < 4*δ) :
    ∀ i, (c₀ i-a₀ i)^2 < 4*δ*c₀ i := by
  intro i
  have hpos : 0 < a₀ i := by rw [silent_prior hQ]; exact prior_power_pos h1 _
  have hx := momentExcess_bounds hQ.2 (show 2 ≤ i.1+2 by omega) i.2
  have hac : a₀ i ≤ c₀ i := by rw [← sub_nonneg, silent_difference hQ]; exact hx.1
  rcases Nat.eq_zero_or_pos i.1 with h|h
  · apply cap_from_first hpos hac
    rw [silent_difference hQ]
    rw [silent_difference hQ] at hsmall
    exact hx.2.trans_lt (by simpa only [h] using hsmall)
  exact cap_from_ratio hpos hac (hm i) (ratio_bound hQ h1 i) (hbig i.1 h)

end LogBound
end Stationarity

