module
public import Mathlib.Data.Finset.NatAntidiagonal
public import OAI.Probability.DilutedSpin.PoissonCompat
public import Unified.SpectralKernel
import all Unified.SpectralKernel
@[expose] public section


/-! Recombining the two independent Poisson rows by total count.
The conditional sign average at each count is binomial. -/

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Stationarity.PoissonMix
open Signs

def mass (d : ℕ) (r : ℝ) (n : ℕ) : ℝ≥0 := ((signCounts d r : Measure ℕ) {n}).toNNReal

theorem mass_eq {r : ℝ} (hr : 0 ≤ r) (d n : ℕ) :
    (mass d r n : ℝ) = pmf (r * (d+1:ℝ) / 2) n := by
  let L : ℝ := r * (d+1:ℝ) / 2
  have hp : 0 ≤ L := by unfold L; positivity
  change ((poissonMeasure L.toNNReal {n}).toNNReal : ℝ) = pmf L n
  rw [poissonMeasure_singleton]
  change ((ENNReal.ofReal (poissonPMFReal L.toNNReal n)).toNNReal : ℝ) = _
  change (ENNReal.ofReal (poissonPMFReal L.toNNReal n)).toReal = _
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg,
    poissonPMFReal,Real.coe_toNNReal _ hp,pmf]
  ring

def part (d : ℕ) (r : ℝ) (Q : Law) (n : ℕ) :=
  mass d r n • (fixedRow d Q n : Measure Square)

instance (d : ℕ) (r : ℝ) (Q : Law) (n : ℕ) : IsFiniteMeasure (part d r Q n) := by
  unfold part; infer_instance

theorem row_series (d : ℕ) (r : ℝ) (Q : Law) :
    (poissonRow d r Q : Measure Square) = Measure.sum (part d r Q) := by
  ext s hs
  rw [poissonRow,iidRow_apply _ _ _ hs,lintegral_countable',Measure.sum_apply _ hs]
  apply tsum_congr
  intro n
  rw [part,Measure.smul_apply, mass, ENNReal.smul_def, ENNReal.coe_toNNReal
    (measure_ne_top _ _),smul_eq_mul,mul_comm]

def pairLaw (d : ℕ) (Q : Law) (i j : ℕ) :=
  (fixedRow d Q i : Measure Square).prod (fixedRow d Q j : Measure Square)

theorem part_prod (d : ℕ) (r : ℝ) (Q : Law) (i j : ℕ) :
    (part d r Q i).prod (part d r Q j) =
       ((mass d r i : ℝ≥0∞) * mass d r j) • pairLaw d Q i j := by
  apply Measure.prod_eq
  intro s t _ _
  rw [Measure.smul_apply,pairLaw,Measure.prod_prod]
  simp only [part,Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  ring

theorem two_counts {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {Q : Law}
    {f : Pair → ℝ} (hf : Integrable f (both (poissonRow d r Q))) :
    HasSum (fun ij : ℕ × ℕ => pmf (r * (d+1:ℝ)/2) ij.1 * pmf (r * (d+1:ℝ)/2) ij.2 *
      ∫ z, f z ∂pairLaw d Q ij.1 ij.2) (∫ z, f z ∂both (poissonRow d r Q)) := by
  rw [both,row_series,Measure.prod_sum] at hf ⊢
  refine (hasSum_integral_measure hf).congr_fun ?_
  intro ij
  rw [part_prod,integral_smul_measure, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    mass_eq hr,mass_eq hr, smul_eq_mul]

theorem pmf_split (L : ℝ) (i j : ℕ) :
    pmf (L/2) i * pmf (L/2) j =
    pmf L (i+j) * ((Nat.choose (i+j) i : ℝ) / 2^(i+j)) := by
  have hw := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at hw
  have he : (Nat.choose (i+j) i : ℝ) * i.factorial * j.factorial = (Nat.factorial (i+j) : ℝ) :=
    by exact_mod_cast hw
  unfold pmf
  rw [show -L = -(L/2) + -(L/2) by ring,Real.exp_add,pow_add,pow_add,div_pow,div_pow]
  field_simp
  rw [← he]
  ring

def conditioned (d : ℕ) (Q : Law) (f : Pair → ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ((Nat.choose n ij.1 : ℝ) / 2^n) *
    ∫ z, f z ∂pairLaw d Q ij.1 ij.2

theorem total_count {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {Q : Law}
    {f : Pair → ℝ} (hf : Integrable f (both (poissonRow d r Q))) :
    HasSum (fun n => pmf (r * (d+1:ℝ)) n * conditioned d Q f n)
      (∫ z, f z ∂both (poissonRow d r Q)) := by
  refine ((two_counts hr hf).tsum_fiberwise (fun ij => ij.1 + ij.2)).congr_fun ?_
  intro n
  have e : (fun ij : ℕ × ℕ => ij.1 + ij.2) ⁻¹' {n} =
      (↑(Finset.HasAntidiagonal.antidiagonal n) : Set (ℕ × ℕ)) := by
    ext x; simp [Finset.HasAntidiagonal.mem_antidiagonal]
  rw [e]
  refine Eq.trans ?_ (Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n)
    (fun ij : ℕ × ℕ => pmf (r * (d+1:ℝ)/2) ij.1 * pmf (r * (d+1:ℝ)/2) ij.2 *
      ∫ z, f z ∂pairLaw d Q ij.1 ij.2)).symm
  rw [conditioned,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [pmf_split, Finset.HasAntidiagonal.mem_antidiagonal.mp hij, mul_assoc]

end Stationarity.PoissonMix
