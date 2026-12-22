module
public import Mathlib.MeasureTheory.Integral.Prod
public import Stationarity.Endpoints
import all Stationarity.Endpoints
public import Stationarity.LogSeries
import all Stationarity.LogSeries
@[expose] public section


/-!
# Entropy series for a calibrated clause message

Throughout p is the prior probability of the event that the clause asks
for help, and y its posterior. We include the full endpoint y = 1.
The only inverse moment needed is that of the *prior* survival.
-/

open Filter MeasureTheory Set
namespace Stationarity
noncomputable section

/-- After removing the linear part, all coefficients are positive. -/
def entropyTail (x : ℝ) : ℝ := x + (1-x) * Real.log (1-x)

/-- The value at full disclosure is obtained by telescoping. -/
theorem momentWeight_sum : HasSum (fun n : ℕ => momentWeight (n,0)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (momentWeight_pos (n,0)).le)]
  let f (n : ℕ) := 1 / ((n:ℝ) + 1)
  have he (n : ℕ) : momentWeight (n,0) = f n - f (n+1) := by
    simp only [momentWeight,f,Nat.cast_add,Nat.cast_one]
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    field_simp
    ring
  simp_rw [he, Finset.sum_range_sub' f, show f 0 = 1 by simp [f]]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem entropyTail_series {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => momentWeight (n,0) * x^(n+2)) (entropyTail x) := by
  rcases hx.2.eq_or_lt with he|hl
  · subst x
    simpa [entropyTail] using momentWeight_sum
  have h := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx.1).trans_lt hl)
  have h' := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, Nat.cast_one, pow_one, div_one,
    Nat.cast_add, show ∀ z : ℝ, z + 1 + 1 = z + 2 by intro z; ring] at h'
  rw [show entropyTail x =
    x * (-Real.log (1-x)) - (-Real.log (1-x) - x) by unfold entropyTail; ring]
  apply ((h.mul_left x).sub h').congr_fun
  intro n
  unfold momentWeight
  rw [show n+2 = n+1+1 by omega, pow_succ x (n+1)]
  field_simp
  ring

theorem entropyTail_mem_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    entropyTail x ∈ Icc (0:ℝ) 1 := by
  have h := entropyTail_series hx
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds h (Eventually.of_forall fun s =>
    Finset.sum_nonneg fun n _ => mul_nonneg (momentWeight_pos _).le (pow_nonneg hx.1 _)),
    hasSum_le (fun n => mul_le_of_le_one_right (momentWeight_pos _).le
      (pow_le_one₀ hx.1 hx.2)) h momentWeight_sum⟩

theorem entropyTail_pair {x p : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1) :
    HasSum (fun i : ℕ × ℕ => momentWeight i * x^(i.1+2) * p^i.2)
      (entropyTail x * (1-p)⁻¹) := by
  have h := entropyTail_series hx
  have g := hasSum_geometric_of_lt_one hp.1 hp.2
  exact h.mul g (h.summable.mul_of_nonneg g.summable
    (fun n => mul_nonneg (momentWeight_pos _).le (pow_nonneg hx.1 _))
    (fun l => pow_nonneg hp.1 l))


private def clauseTerm (i : ℕ × ℕ) (p : Square) :=
  momentWeight i * (((p.2:ℝ)^(i.1+2) - (p.1:ℝ)^(i.1+2)) * (p.1:ℝ)^i.2)

private def clauseBound (i : ℕ × ℕ) (p : Square) := momentWeight i * (p.1:ℝ)^i.2

private def clauseTail (p : Square) :=
  (entropyTail p.2 - entropyTail p.1) * (1-(p.1:ℝ))⁻¹

private theorem clause_bound_sum (p : Square) (hp : (p.1:ℝ) < 1) :
    HasSum (fun i => clauseBound i p) (1-(p.1:ℝ))⁻¹ := by
  have g := hasSum_geometric_of_lt_one p.1.property.1 hp
  rw [← one_mul (1-(p.1:ℝ))⁻¹]
  exact momentWeight_sum.mul g (momentWeight_sum.summable.mul_of_nonneg g.summable
    (fun n => (momentWeight_pos _).le) (fun l => pow_nonneg p.1.property.1 l))

private theorem clause_term_sum (p : Square) (hp : (p.1:ℝ) < 1) :
    HasSum (fun i => clauseTerm i p) (clauseTail p) := by
  have hp' : (p.1:ℝ) ∈ Ico (0:ℝ) 1 := ⟨p.1.property.1,hp⟩
  unfold clauseTail
  rw [sub_mul]
  apply ((entropyTail_pair p.2.property hp').sub (entropyTail_pair p.1.property hp')).congr_fun
  intro i
  unfold clauseTerm
  ring

private theorem abs_sub_unit {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith only [ha.1,hb.2], by linarith only [ha.2,hb.1]⟩

private theorem clause_term_bound (i : ℕ × ℕ) (p : Square) :
    ‖clauseTerm i p‖ ≤ clauseBound i p := by
  have hp := pow_nonneg p.1.property.1 i.2
  rw [Real.norm_eq_abs, clauseTerm, abs_mul, abs_mul, abs_of_nonneg (momentWeight_pos i).le,
    abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp
    (abs_sub_unit ⟨pow_nonneg p.2.property.1 _,pow_le_one₀ p.2.property.1 p.2.property.2⟩
      ⟨pow_nonneg p.1.property.1 _,pow_le_one₀ p.1.property.1 p.1.property.2⟩))
    (momentWeight_pos i).le

variable {μ : Measure Square} [IsProbabilityMeasure μ]

private theorem clause_term_integral (μ : Measure Square) [IsProbabilityMeasure μ] (i : ℕ × ℕ) :
    (∫ p, clauseTerm i p ∂μ) = momentWeight i * momentExcess μ (i.1+2) i.2 := by
  have hi : Integrable (fun p : Square => (p.2:ℝ)^(i.1+2) * (p.1:ℝ)^i.2) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun p : Square => (p.1:ℝ)^(i.1+2) * (p.1:ℝ)^i.2) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  simp_rw [clauseTerm, sub_mul, integral_const_mul, integral_sub hi hj]
  simp only [momentExcess, mixedMoment, pow_zero, one_mul, pow_add, mul_assoc]

private theorem clause_tail_integral_series
    (hlt : ∀ᵐ p ∂μ, (p.1:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1-(p.1:ℝ))⁻¹) μ) :
    HasSum (fun i : ℕ × ℕ => momentWeight i * momentExcess μ (i.1+2) i.2)
      (∫ p, clauseTail p ∂μ) := by
  have hb := hlt.mono (fun p hp => clause_bound_sum p hp)
  have hm (i : ℕ × ℕ) : AEStronglyMeasurable (clauseTerm i) μ := by
    refine Continuous.aestronglyMeasurable ?_
    unfold clauseTerm
    fun_prop
  have hh := hasSum_integral_of_dominated_convergence
    (F := clauseTerm) (f := clauseTail) clauseBound hm
    (fun i => Eventually.of_forall (clause_term_bound i))
    (hb.mono fun _ h => h.summable) (hi.congr (hb.mono fun _ h => h.tsum_eq.symm))
    (hlt.mono (fun p hp => clause_term_sum p hp))
  exact hh.congr_fun (fun i => (clause_term_integral μ i).symm)


omit [IsProbabilityMeasure μ] in
private theorem clause_tail_integrable
    (hlt : ∀ᵐ p ∂μ, (p.1:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1-(p.1:ℝ))⁻¹) μ) :
    Integrable clauseTail μ := by
  refine hi.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold clauseTail entropyTail
    fun_prop
  · filter_upwards [hlt] with p hp
    have hg : 0 ≤ (1-(p.1:ℝ))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hp.le)
    rw [clauseTail, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
    exact mul_le_of_le_one_left hg (abs_sub_unit (entropyTail_mem_unit p.2.property)
      (entropyTail_mem_unit p.1.property))

private theorem clause_tail_decompose (p : Square) (hp : (p.1:ℝ) < 1) :
    bracket (1 - (p.1:ℝ)) (1 - (p.2:ℝ)) =
      clauseTail p - ((p.2:ℝ)-p.1) * (1-(p.1:ℝ))⁻¹ := by
  have hn := (sub_pos.mpr hp).ne'
  unfold bracket clauseTail entropyTail
  field_simp
  ring

private theorem clause_linear (hc : Calibrated μ)
    (hi : Integrable (fun p : Square => (1-(p.1:ℝ))⁻¹) μ) :
    Integrable (fun p : Square => ((p.2:ℝ)-p.1) * (1-(p.1:ℝ))⁻¹) μ ∧
    (∫ p : Square, ((p.2:ℝ)-p.1) * (1-(p.1:ℝ))⁻¹ ∂μ) = 0 := by
  have hm : Measurable[priorInfo] (Prod.fst : Square → UnitI) := comap_measurable _
  exact affine_cancels hc
    ((measurable_const.sub (measurable_subtype_coe.comp hm)).inv.stronglyMeasurable) hi

/-- Only the inverse prior survival needs to be integrable. The posterior
survival may vanish, even on an event of positive probability. -/
theorem clause_bracket_integrable (hc : Calibrated μ)
    (hlt : ∀ᵐ p ∂μ, (p.1:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1-(p.1:ℝ))⁻¹) μ) :
    Integrable (fun p : Square => bracket (1-(p.1:ℝ)) (1-(p.2:ℝ))) μ :=
  ((clause_tail_integrable hlt hi).sub (clause_linear hc hi).1).congr
    (hlt.mono fun p hp => (clause_tail_decompose p hp).symm)

/-- The clause entropy difference as a convergent double sum.
The conditional linear term has vanished by calibration. -/
theorem clause_series (hc : Calibrated μ)
    (hlt : ∀ᵐ p ∂μ, (p.1:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1-(p.1:ℝ))⁻¹) μ) :
    HasSum (fun i : ℕ × ℕ => momentWeight i * momentExcess μ (i.1+2) i.2)
      (∫ p : Square, bracket (1-(p.1:ℝ)) (1-(p.2:ℝ)) ∂μ) := by
  have he : (fun p : Square => bracket (1-(p.1:ℝ)) (1-(p.2:ℝ)))
      =ᵐ[μ] fun p => clauseTail p - ((p.2:ℝ)-p.1) * (1-(p.1:ℝ))⁻¹ :=
    hlt.mono (fun p hp => clause_tail_decompose p hp)
  obtain ⟨hl, hz⟩ := clause_linear hc hi
  rw [integral_congr_ae he, integral_sub (clause_tail_integrable hlt hi) hl, hz, sub_zero]
  exact clause_tail_integral_series hlt hi


/-- Prior and reported probabilities of two independent simultaneous events. -/
def pairProduct (x : Square × Square) : Square :=
  (⟨(x.1.1:ℝ) * (x.2.1:ℝ), mul_nonneg x.1.1.property.1 x.2.1.property.1,
     (mul_le_of_le_one_right x.1.1.property.1 x.2.1.property.2).trans x.1.1.property.2⟩,
   ⟨(x.1.2:ℝ) * (x.2.2:ℝ), mul_nonneg x.1.2.property.1 x.2.2.property.1,
     (mul_le_of_le_one_right x.1.2.property.1 x.2.2.property.2).trans x.1.2.property.2⟩)

theorem measurable_pairProduct : Measurable pairProduct := by
  apply Continuous.measurable
  unfold pairProduct
  fun_prop

def mulLaw (A Q : Law) : Law :=
  ProbabilityMeasure.map
    (⟨(A : Measure Square).prod (Q : Measure Square), inferInstance⟩ :
      ProbabilityMeasure (Square × Square)) measurable_pairProduct.aemeasurable

theorem mulLaw_measure (A Q : Law) :
    (mulLaw A Q : Measure Square) =
      ((A : Measure Square).prod (Q : Measure Square)).map pairProduct := rfl

theorem mulLaw_moment (A Q : Law) (n l : ℕ) :
    mixedMoment (mulLaw A Q : Measure Square) n l =
      mixedMoment A n l * mixedMoment Q n l := by
  have hc : Continuous (fun p : Square => (p.2:ℝ)^n * (p.1:ℝ)^l) := by fun_prop
  unfold mixedMoment
  rw [mulLaw_measure, integral_map measurable_pairProduct.aemeasurable hc.aestronglyMeasurable,
    ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [pairProduct]
  ring

/-- Multiply an independent background literal drawn from A by d input
literal pairs drawn from Q. A = Q gives an ordinary clause. -/
def starClause : ℕ → Law → Law → Law
  | 0, A, _ => A
  | d+1, A, Q => mulLaw (starClause d A Q) Q

def clauseCost (d : ℕ) (A Q : Law) : ℝ :=
  ∫ p : Square, bracket (1-(p.1:ℝ)) (1-(p.2:ℝ)) ∂(starClause d A Q : Measure Square)

/-- Exact factorization for independent inputs of any arity. -/
theorem starClause_moment (d : ℕ) (A Q : Law) (n l : ℕ) :
    mixedMoment (starClause d A Q : Measure Square) n l =
      mixedMoment A n l * (mixedMoment Q n l)^d := by
  induction d with
  | zero => simp [starClause]
  | succ d ih =>
    rw [starClause, mulLaw_moment, ih, pow_succ, mul_assoc]

theorem starClause_calibrated {A Q : Law} (ha : Calibrated A) (hq : Calibrated Q)
    (d : ℕ) : Calibrated (starClause d A Q : Measure Square) := by
  intro l
  rw [starClause_moment, starClause_moment, ha, hq]

def PriorSurvival (A : Law) : Prop :=
  (∀ᵐ p ∂(A : Measure Square), (p.1:ℝ) < 1) ∧
  Integrable (fun p : Square => (1-(p.1:ℝ))⁻¹) (A : Measure Square)

theorem priorSurvival_of_admissible {ρ : ProbabilityMeasure UnitI} {A : Law}
    (hA : A ∈ admissible ρ) (hlt : ∀ᵐ x : UnitI ∂(ρ : Measure UnitI), (x:ℝ) < 1)
    (hi : Integrable (fun x : UnitI => (1-(x:ℝ))⁻¹) (ρ : Measure UnitI)) :
    PriorSurvival A := by
  rw [← hA.1] at hlt hi
  exact ⟨ae_of_ae_map measurable_fst.aemeasurable hlt, hi.comp_measurable measurable_fst⟩


/-- The expected inverse survival of a product is finite if it is finite
for just one independent factor. -/
theorem PriorSurvival.mulLaw {A : Law} (ha : PriorSurvival A) (Q : Law) :
    PriorSurvival (Stationarity.mulLaw A Q) := by
  let m := (A : Measure Square).prod (Q : Measure Square)
  have he : ∀ᵐ z ∂m, (z.1.1:ℝ) < 1 := Measure.quasiMeasurePreserving_fst.ae ha.1
  have hb (z : Square × Square) : ((pairProduct z).1:ℝ) ≤ (z.1.1:ℝ) :=
    mul_le_of_le_one_right z.1.1.property.1 z.2.1.property.2
  have hm : Measurable (fun p : Square => (1-(p.1:ℝ))⁻¹) := by fun_prop
  unfold PriorSurvival
  rw [mulLaw_measure, ae_map_iff (p := fun p : Square => (p.1:ℝ) < 1) measurable_pairProduct.aemeasurable
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const),
    integrable_map_measure hm.aestronglyMeasurable measurable_pairProduct.aemeasurable]
  refine ⟨he.mono (fun z hz => lt_of_le_of_lt (hb z) hz), ?_⟩
  have hh : Integrable (fun z : Square × Square => (1-(z.1.1:ℝ))⁻¹) m := by
    simpa only [mul_one] using ha.2.mul_prod
      (integrable_const (μ := (Q : Measure Square)) (1:ℝ))
  refine hh.mono' (hm.comp measurable_pairProduct).aestronglyMeasurable ?_
  filter_upwards [he] with z hz
  change ‖(1-((pairProduct z).1:ℝ))⁻¹‖ ≤ (1-(z.1.1:ℝ))⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ((hb z).trans hz.le)))]
  exact inv_anti₀ (sub_pos.mpr hz) (sub_le_sub_left (hb z) 1)

theorem PriorSurvival.starClause {A : Law} (ha : PriorSurvival A) (Q : Law) (d : ℕ) :
    PriorSurvival (Stationarity.starClause d A Q) := by
  induction d with
  | zero => exact ha
  | succ d ih => exact ih.mulLaw Q

theorem clauseCost_series {A Q : Law} (ha : Calibrated A) (hq : Calibrated Q)
    (hs : PriorSurvival A) (d : ℕ) :
    HasSum (fun i : Index => momentWeight i *
      (moment A i * moment Q i^d -
        mixedMoment A 0 (i.1+2+i.2) * (mixedMoment Q 0 (i.1+2+i.2))^d))
      (clauseCost d A Q) := by
  have h := hs.starClause Q d
  apply (clause_series (starClause_calibrated ha hq d) h.1 h.2).congr_fun
  intro i
  simp only [momentExcess, starClause_moment, moment]


variable {ρ : ProbabilityMeasure UnitI} {Q R TQ : Law}

/-- Difference of two actual independent clause expectations. -/
theorem clause_change_series (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ)
    (hlt : ∀ᵐ x : UnitI ∂(ρ : Measure UnitI), (x:ℝ) < 1)
    (hi : Integrable (fun x : UnitI => (1-(x:ℝ))⁻¹) (ρ : Measure UnitI))
    (d : ℕ) (r : ℝ) :
    HasSum (fun i : Index => r*d*(momentWeight i*(moment R i^(d+1)-moment Q i^(d+1))))
      (r*d*(clauseCost d R R - clauseCost d Q Q)) := by
  have a := clauseCost_series hQ.2 hQ.2 (priorSurvival_of_admissible hQ hlt hi) d
  have b := clauseCost_series hR.2 hR.2 (priorSurvival_of_admissible hR hlt hi) d
  apply ((b.sub a).mul_left (r*d)).congr_fun
  intro i
  rw [prior_moment_eq hR hQ]
  ring

/-- Difference of two inserted clauses integrated against a common
independent background, whose law is TQ under the site likelihood. -/
theorem insertion_series
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) (hT : TQ ∈ admissible ρ)
    (hlt : ∀ᵐ x : UnitI ∂(ρ : Measure UnitI), (x:ℝ) < 1)
    (hi : Integrable (fun x : UnitI => (1-(x:ℝ))⁻¹) (ρ : Measure UnitI))
    (d : ℕ) (r : ℝ) :
    HasSum (fun i : Index =>
      r*(d+1:ℝ)*(momentWeight i*moment TQ i*(moment R i^d-moment Q i^d)))
      (r*(d+1:ℝ)*(clauseCost d TQ R - clauseCost d TQ Q)) := by
  have hs := priorSurvival_of_admissible hT hlt hi
  have a := clauseCost_series hT.2 hQ.2 hs d
  have b := clauseCost_series hT.2 hR.2 hs d
  apply ((b.sub a).mul_left (r*(d+1:ℝ))).congr_fun
  intro i
  rw [prior_moment_eq hR hQ]
  ring


end
end Stationarity

