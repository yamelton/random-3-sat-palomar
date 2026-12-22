module
public import Unified.MellinProject
import all Unified.MellinProject
@[expose] public section


/-! The two projected insertions need only a deterministic inversion
identity and its scalar absolute integral estimate. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause Function
variable {Q R : Law} {d : ℕ} {ρ : ProbabilityMeasure UnitI} {r : ℝ} {Ω : Type}
  [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {F : Square → Square → Ω → ℝ} {u : Square → Square → ℝ}

structure ScalarIntegral (μ : Measure Ω) (F : Square → Square → Ω → ℝ)
    (u : Square → Square → ℝ) : Prop where
  meas : Measurable (uncurry (uncurry F))
  inversion : ∀ p q : Square, (p.1:ℝ) < 1 → (q.1:ℝ) < 1 →
    u p q = ∫ x, F p q x ∂μ
  bound : ∃ K : ℝ, ∀ p q : Square, (p.1:ℝ) < 1 → (q.1:ℝ) < 1 →
    Integrable (F p q) μ ∧ (∫ x, ‖F p q x‖ ∂μ) ≤ K * (W p * W q)

theorem ScalarIntegral.exchange (h : ScalarIntegral μ F u)
    (hp : PriorSurvival Q) (hr : PriorSurvival R) :
    (∀ᵐ x ∂μ, Integrable (fun p => ∫ q, F p q x ∂(R : Measure Square)) (Q : Measure Square)) ∧
    Integrable (fun p => ∫ q, u p q ∂(R : Measure Square)) (Q : Measure Square) ∧
    Integrable (fun x => ∫ p, ∫ q, F p q x ∂(R : Measure Square) ∂(Q : Measure Square)) μ ∧
    (∫ p, ∫ q, u p q ∂(R : Measure Square) ∂(Q : Measure Square)) =
      ∫ x, ∫ p, ∫ q, F p q x ∂(R : Measure Square) ∂(Q : Measure Square) ∂μ := by
  let ν := (Q : Measure Square).prod (R : Measure Square)
  have ok : ∀ᵐ t ∂ν, (t.1.1:ℝ) < 1 ∧ (t.2.1:ℝ) < 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hp.1).and
      (Measure.quasiMeasurePreserving_snd.ae hr.1)
  obtain ⟨K,k⟩ := h.bound
  have a : Integrable W (Q : Measure Square) := (integrable_const 1).add hp.2
  have b : Integrable W (R : Measure Square) := (integrable_const 1).add hr.2
  have hi : Integrable (uncurry (uncurry F)) (ν.prod μ) := by
    refine (integrable_prod_iff h.meas.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ok.mono fun t ht => (k _ _ ht.1 ht.2).1
    refine ((a.mul_prod b).const_mul K).mono'
      h.meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ok] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (k _ _ ht.1 ht.2).2
  have he : uncurry u =ᵐ[ν] fun t => ∫ x, F t.1 t.2 x ∂μ :=
    ok.mono fun t ht => h.inversion _ _ ht.1 ht.2
  have hu : Integrable (uncurry u) ν := hi.integral_prod_left.congr he.symm
  have hv : (fun x => ∫ p, ∫ q, F p q x ∂(R : Measure Square) ∂(Q : Measure Square)) =ᵐ[μ]
      fun x => ∫ t, F t.1 t.2 x ∂ν := by
    filter_upwards [(integrable_prod_iff' hi.aestronglyMeasurable).mp hi |>.1] with x hx
    exact integral_integral (f:=fun p q => F p q x) hx
  refine ⟨?_,hu.integral_prod_left,hi.integral_prod_right.congr hv.symm,?_⟩
  · filter_upwards [(integrable_prod_iff' hi.aestronglyMeasurable).mp hi |>.1] with x hx
    exact hx.integral_prod_left
  change (fun t => u t.1 t.2) =ᵐ[ν] _ at he
  rw [integral_integral hu,integral_congr_ae he,integral_congr_ae hv]
  exact integral_integral_swap hi

theorem ScalarIntegral.signed_exchange (h : ScalarIntegral μ F u)
    (d : ℕ) (hp : PriorSurvival Q) (hr : PriorSurvival R) :
    signed d Q R (fun p => signed d Q R (u p)) =
      ∫ x, signed d Q R (fun p => signed d Q R (fun q => F p q x)) ∂μ := by
  have q : PriorSurvival (warning d Q) := hp.starClause Q (d-1)
  have t : PriorSurvival (warning d R) := hr.starClause R (d-1)
  obtain ⟨ha,aa,ia,ea⟩ := h.exchange t t
  obtain ⟨hb,ab,ib,eb⟩ := h.exchange t q
  obtain ⟨hc,ba,ic,ec⟩ := h.exchange q t
  obtain ⟨hd,bb,id',ed⟩ := h.exchange q q
  unfold signed
  rw [integral_sub aa ab,integral_sub ba bb,ea,eb,ec,ed,← integral_sub ia ib,
    ← integral_sub ic id']
  refine (integral_sub (ia.sub ib) (ic.sub id')).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ha,hb,hc,hd] with x ta tb tc td
  simp only [Pi.sub_apply,integral_sub ta tb,integral_sub tc td]

end Stationarity.PoissonMix
