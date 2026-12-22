module
public import Stationarity.MomentTail
import all Stationarity.MomentTail
public import Stationarity.Spectral
import all Stationarity.Spectral
public import Mathlib.Analysis.Normed.Group.FunctionSeries
@[expose] public section


/-!
Here the laws are actual Borel probability measures, not formal moment
arrays. The regularity of the score is proved from both orientations
of the comparison. No continuity of the output map is needed.
-/

open Set Filter MeasureTheory Topology
noncomputable section
namespace Stationarity

abbrev Law := ProbabilityMeasure Square
abbrev Index := ℕ × ℕ
def moment (Q : Law) (i : Index) :=
  mixedMoment (Q : Measure Square) (i.1 + 2) i.2

theorem moment_unit (Q : Law) (i : Index) : moment Q i ∈ Icc (0:ℝ) 1 :=
  mixedMoment_mem_unit _ _ _

theorem moment_cont (i : Index) : Continuous (fun Q => moment Q i) :=
  continuous_mixedMoment _ _

variable {ρ : ProbabilityMeasure UnitI} {Q R : Law}

theorem moment_ext (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ)
    (he : moment Q = moment R) : Q = R := by
  apply ProbabilityMeasure.toMeasure_injective
  exact eq_of_mixedMoment (hQ.1.trans hR.1.symm) hQ.2 hR.2 fun n l =>
    congrFun he (n,l)

def envelope (Q : Law) (i : Index) :=
  mixedMoment (Q : Measure Square) 0 (i.2+1)

theorem moment_bound (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ)
    (i : Index) : moment R i ≤ envelope Q i := by
  apply (mixedMoment_le_prior (R : Measure Square) hR.2 i.1 i.2).trans_eq
  let f := fun t : UnitI => (t : ℝ)^(i.2+1)
  have hc : Continuous f := continuous_subtype_val.pow _
  have he := congrArg (fun m => ∫ t, f t ∂m) (hR.1.trans hQ.1.symm)
  simp only [integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable] at he
  simpa only [envelope,mixedMoment,pow_zero,one_mul,f] using he

theorem envelope_summable (hQ : Q ∈ admissible ρ)
    (hlt : ∀ᵐ x : UnitI ∂(ρ : Measure UnitI), (x:ℝ) < 1)
    (hi : Integrable (fun x : UnitI => (1-(x:ℝ))⁻¹) (ρ : Measure UnitI)) :
    Summable (fun i => momentWeight i * envelope Q i) := by
  rw [← hQ.1] at hlt hi
  exact summable_weighted_prior (ae_of_ae_map measurable_fst.aemeasurable hlt)
    (hi.comp_measurable measurable_fst)

variable {d : ℕ} {r : ℝ}

def variation (d : ℕ) (r : ℝ) (Q R : Law) (i : Index) : ℝ :=
  r*((d:ℝ)+1)* (momentWeight i*|moment Q i^d - moment R i^d|) +
    r*d*(momentWeight i*|moment Q i^(d+1)-moment R i^(d+1)|)

theorem variation_symm (d : ℕ) (r : ℝ) (Q R : Law) : variation d r Q R = variation d r R Q := by
  funext i
  simp only [variation, abs_sub_comm (moment Q i ^ d),abs_sub_comm (moment Q i ^ (d+1))]

theorem variation_bound (hd : 1 ≤ d) (hr : 0 < r)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) (i : Index) :
    ‖variation d r Q R i‖ ≤ (r*(d+1:ℝ) + r*d) * (momentWeight i * envelope Q i) := by
  have he (n : ℕ) (hn : 1 ≤ n) : |moment Q i^n - moment R i^n| ≤ envelope Q i := by
    have hu (X : Law) (hX : X ∈ admissible ρ) : moment X i ^ n ≤ envelope Q i :=
      (pow_le_of_le_one (moment_unit X i).1 (moment_unit X i).2
        (Nat.ne_of_gt hn)).trans (moment_bound hQ hX i)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (pow_nonneg (moment_unit R i).1 n)).trans (hu Q hQ),
      (sub_le_self _ (pow_nonneg (moment_unit Q i).1 n)).trans (hu R hR)⟩
  have hw := momentWeight_pos i
  unfold variation
  rw [Real.norm_of_nonneg (by positivity), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (he d hd) hw.le) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (he (d+1) (Nat.succ_pos d)) hw.le) (by positivity))

theorem variation_cont (hd : 1 ≤ d) (hr : 0 < r)
    (hQ : Q ∈ admissible ρ) (hs : Summable (fun i => momentWeight i * envelope Q i)) :
    ContinuousOn (fun R => ∑' i, variation d r Q R i) (admissible ρ) := by
  apply continuousOn_tsum (f := fun i R => variation d r Q R i) _
    (hs.mul_left (r*(d+1:ℝ)+r*d)) (fun i R hR => variation_bound hd hr hQ hR i)
  intro i
  have hc := moment_cont i
  unfold variation
  exact ((continuous_const.mul (continuous_const.mul
    (continuous_const.sub (hc.pow d)).abs)).add
    (continuous_const.mul (continuous_const.mul
    (continuous_const.sub (hc.pow (d+1))).abs))).continuousOn

/-- All analytic inputs used to compare two laws. The curve has the
first insertion series, the clause difference and the two-insertion
representation. No score inequality is a field of this structure. -/
structure Segment (d : ℕ) (r : ℝ) (Q R TQ : Law) (Δ : ℝ) where
  comp : Comparison d r momentWeight (moment Q) (moment R) (moment TQ) Δ
  spectral : SpectralData comp.site

theorem score_difference {TQ : Law} {Δ : ℝ} (P : Segment d r Q R TQ Δ)
    (hr : 0 < r) (hs : Summable (variation d r Q R)) :
    -Δ ≤ ∑' i, variation d r Q R i := by
  have h := (P.comp.clause.sub P.comp.initial)
  have hV := P.comp.site.remainder_nonneg P.spectral.nonneg
  rw [P.comp.site.taylor] at hV
  refine le_trans (b := P.comp.site.value 1 - P.comp.site.value 0 - Δ -
      P.comp.site.slope 0) (by linarith only [hV]) (hasSum_le ?_ h hs.hasSum)
  intro i
  have hw := (momentWeight_pos i).le
  have hm := moment_unit TQ i
  have hb (x : ℝ) : -(momentWeight i * moment TQ i * x) ≤ momentWeight i * |x| := by
    rw [mul_assoc, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs x) hm.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) hm.2)
  unfold variation
  rw [sub_eq_add_neg, add_comm, ← mul_neg, abs_sub_comm (moment Q i ^ d),
    abs_sub_comm (moment Q i ^ (d+1))]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb _) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hw)
      (by positivity))

end Stationarity

