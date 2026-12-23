module
public import Joint.Quotient
import all Joint.Quotient
@[expose] public section


/-! Literal Poisson-list formula for the denominator in the submission.
The count in each list has mean w((0,1)), marks have law w/w((0,1)),
and the two products are independent. -/

open Filter MeasureTheory Set
open scoped unitInterval NNReal ENNReal
noncomputable section

namespace Random3SAT.Joint
open Unified.Quotient Unified.ConcreteSite
open Stationarity Stationarity.Signs
open ThreeSat ThreeSat.Tree

def countMean (w : Intensity) : ℝ≥0 := (w.val univ).toNNReal

def markLaw (w : Intensity) : Measure I := (w.val univ)⁻¹ • w.val

theorem marks_prob {w : Intensity} (h : w.val ≠ 0) : IsProbabilityMeasure (markLaw w) := by
  constructor
  rw [markLaw,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
    (Measure.measure_univ_ne_zero.mpr h) (measure_ne_top _ _)]

theorem marks_support (w : Intensity) :
    ∀ᵐ p : I ∂markLaw w, (p:ℝ) ∈ Ioo (0:ℝ) 1 :=
  Measure.ae_smul_measure (w.property.2.1.and w.property.2.2.1) _

def absence : Output I I := fun _ p =>
  ⟨∏ i, (1-(p i:ℝ)), Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (p i).2.2),
    Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (p i).2.2)
      (fun i _ => sub_le_self _ (p i).2.1)⟩

@[fun_prop] theorem absence_meas (n : ℕ) : Measurable (absence n) := by
  unfold absence
  fun_prop

def listLaw (w : Intensity) := mix (countMean w) (markLaw w) absence

def S (w : Intensity) : ℝ :=
  -(∫ p, Real.log ((p.1:ℝ) + p.2 - (p.1:ℝ)*p.2) ∂(listLaw w).prod (listLaw w))

theorem recover_marks {w : Intensity} (h : w.val ≠ 0) :
    w.val univ • markLaw w = w.val := by
  rw [markLaw,smul_smul,ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr h)
    (measure_ne_top _ _),one_smul]

theorem list_moment {w : Intensity} (h : w.val ≠ 0) (n : ℕ) :
    (∫ x, (x:ℝ)^n ∂listLaw w) = Real.exp (exponent w n) := by
  haveI := marks_prob h
  have hi : Integrable (fun p : I => (1 - (p:ℝ))^n) (markLaw w) :=
    (show Continuous (fun p : I => (1 - (p:ℝ))^n) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : exponent w n = (countMean w:ℝ) * ((∫ p, (1 - (p:ℝ))^n ∂markLaw w) - 1) := by
    unfold exponent countMean
    conv_lhs => rw [← recover_marks h]
    rw [integral_smul_measure,smul_eq_mul,ENNReal.coe_toNNReal_eq_toReal,
      integral_sub hi (integrable_const _)]
    simp
  rw [he]
  refine (Info.compound_mean (Mean.of_int hi) (countMean w) absence_meas
    (g:=fun x : I => (x:ℝ)^n) (by fun_prop) (fun x => pow_nonneg x.2.1 _) ?_).eq
  intro k v
  change (∏ i, (1-(v i:ℝ)))^n = _
  rw [Finset.prod_pow]

theorem independent_lists {w : Intensity} (h : w.val ≠ 0) :
    (background w).μ = ((listLaw w).prod (listLaw w)).map flipPair := by
  haveI := marks_prob h
  haveI : IsProbabilityMeasure (listLaw w) := mix_prob _ _ absence_meas
  change ((process w).law : Measure Square).map flipPair = _
  rw [independent_of_moments _ _ (list_moment h)]

theorem pair_formula (p : Square) : Z (flipPair p) = (p.1:ℝ) + p.2 - (p.1:ℝ)*p.2 := by
  change 1 - (1 - (p.1:ℝ)) * (1 - (p.2:ℝ)) = _
  ring

theorem S_eq {w : Intensity} (h : w.val ≠ 0) : S w = (background w).mean := by
  erw [Background.mean,independent_lists h,integral_map flipPair_meas.aemeasurable
    Z_m.log.neg.aestronglyMeasurable,S,← integral_neg]
  simp only [Pi.neg_apply,pair_formula]

theorem poisson_formula {w : Intensity} (h : w.val ≠ 0) :
    0 < S w ∧ R3 w =
      (32/27) * ((∑' j : ℕ, (∫ p, (p:ℝ)^(j+1) ∂w.val) ^ ((3:ℝ)/2) / (j+1:ℝ)) / S w)^2 := by
  rw [S_eq h]
  exact ⟨(positive w).mpr h,rfl⟩

theorem site_integral {w : Intensity} (h : w.val ≠ 0) :
    Integrable (fun p : Square => Real.log ((p.1:ℝ) + p.2 - (p.1:ℝ)*p.2))
      ((listLaw w).prod (listLaw w)) := by
  have hi := (background w).site_integrable
  rw [independent_lists h] at hi
  have ha := (hi.comp_measurable flipPair_meas).neg
  change Integrable (fun p => - -Real.log (Z (flipPair p))) _ at ha
  simpa only [pair_formula,neg_neg] using ha

theorem series {w : Intensity} (h : w.val ≠ 0) :
    Summable (fun j : ℕ => (∫ p, (p:ℝ)^(j+1) ∂w.val) ^ ((3:ℝ)/2) / (j+1:ℝ)) ∧
    0 < ∑' j : ℕ, (∫ p, (p:ℝ)^(j+1) ∂w.val) ^ ((3:ℝ)/2) / (j+1:ℝ) := by
  have hw := moments_regular w.property.2.2.1 w.property.2.2.2
  have hs := hw.B_sm (by decide : 0 < 2)
  have h0 := lt_of_le_of_ne (hw.nn 0) (Ne.symm (mt (intensity_zero w).mp h))
  have hp := hs.tsum_pos
    (fun n => div_nonneg (Real.rpow_nonneg (hw.nn n) _) (den_pos n).le)
    0 (div_pos (Real.rpow_pos_of_pos h0 _) (den_pos 0))
  unfold Bterm at hs
  simpa only [Bterm,moments,den,show gamma 2 = 3/2 by norm_num [gamma]] using And.intro hs hp

/-- The admissibility conditions in the submission exclude the zero measure. -/
def PoissonValues : Set ℝ := {a | ∃ w : Intensity, w.val ≠ 0 ∧
  a = (32/27) * ((∑' j : ℕ, (∫ p, (p:ℝ)^(j+1) ∂w.val) ^ ((3:ℝ)/2) / (j+1:ℝ)) / S w)^2}

theorem poisson_values : PoissonValues = Values := by
  ext a
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨w,hw,he.trans (poisson_formula hw).2.symm⟩
  rintro ⟨w,hw,he⟩
  exact ⟨w,hw,he.trans (poisson_formula hw).2⟩

end Random3SAT.Joint
