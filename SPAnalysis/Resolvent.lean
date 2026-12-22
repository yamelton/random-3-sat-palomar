module
public import SPAnalysis.GramBound
import all SPAnalysis.GramBound
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal RealInnerProductSpace

namespace SurveyPropagation.Fourier

def resolventFactor (σ τ y : ℝ) := (σ-τ)*y/(σ-τ*y)

def resolventWeight (σ τ y : ℝ) := Real.sqrt ((σ-τ*y)/(σ-τ))

private theorem resolve_scalar {σ τ y : ℝ} (t0 : 0 ≤ τ) (st : τ<σ) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    let W := resolventWeight σ τ y
    let f := resolventFactor σ τ y
    0 ≤ W ∧ W ≤ Real.sqrt (σ/(σ-τ)) ∧ 0 ≤ f ∧ f ≤ 1 ∧
    Real.sqrt f*W=Real.sqrt y ∧ (σ-τ)*W^2+τ*y=σ := by
  have den : 0 < σ-τ*y := by linarith only [mul_le_of_le_one_right t0 y1,st]
  have base := sub_pos.mpr st
  have sp := t0.trans_lt st
  have f0 : 0 ≤ resolventFactor σ τ y := div_nonneg (mul_nonneg base.le y0) den.le
  have w0 : 0 ≤ (σ-τ*y)/(σ-τ) := div_nonneg den.le base.le
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg t0 y0)) base.le),f0,?_,?_,?_⟩
  · apply (div_le_iff₀ den).mpr
    linarith only [mul_le_of_le_one_right sp.le y1]
  · unfold resolventWeight
    rw [←Real.sqrt_mul f0]
    congr 1; unfold resolventFactor; field_simp
  · unfold resolventWeight; rw [Real.sq_sqrt w0]; field_simp; ring

def multiplier {a : Frequencies → ℝ} {C : ℝ} (m : Measurable a) (bd : ∀ ω, |a ω| ≤ C) (v : ModeSpace) : ModeSpace :=
  let h : MemLp (fun ω => a ω*v ω) 2 frequencyMeasure := by
    apply ((Lp.memLp v).const_smul C).of_le (m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    apply ae_of_all; intro ω
    change ‖a ω*v ω‖ ≤ ‖C*(v ω)‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg ((abs_nonneg _).trans (bd ω))]
    exact mul_le_mul_of_nonneg_right (bd ω) (norm_nonneg _)
  h.toLp _

theorem multiplier_rep {a : Frequencies → ℝ} {C : ℝ} (m : Measurable a) (bd : ∀ ω, |a ω| ≤ C) (v : ModeSpace) :
    (fun ω => multiplier m bd v ω)=ᵐ[frequencyMeasure] (fun ω => a ω*v ω) := by
  unfold multiplier
  exact MemLp.coeFn_toLp _

theorem damping_m (ρ : ℝ≥0) (w : Law) : Measurable (fun ω : Frequencies => damping ρ w ω.1 ω.2) :=
  measurable_from_prod_countable_right (damping_measurable ρ w)

def resolved (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0 ≤ τ) (st : τ<σ) (v : ModeSpace) : ModeSpace :=
  multiplier (a := fun ω => Real.sqrt (resolventFactor σ τ (damping ρ w ω.1 ω.2))) (C := 1) ((measurable_const.mul (damping_m ρ w)).div (measurable_const.sub (measurable_const.mul (damping_m ρ w)))).sqrt
    (fun ω => by
      change |Real.sqrt (resolventFactor σ τ (damping ρ w ω.1 ω.2))| ≤ 1
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (resolve_scalar t0 st (show 0 ≤ damping ρ w ω.1 ω.2 from Real.exp_nonneg _) (damping_le_one ..)).2.2.2.1) v

private def comparison (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0 ≤ τ) (st : τ<σ) (v : ModeSpace) : ModeSpace :=
  multiplier (a := fun ω => resolventWeight σ τ (damping ρ w ω.1 ω.2)) (C := Real.sqrt (σ/(σ-τ))) ((measurable_const.sub (measurable_const.mul (damping_m ρ w))).div_const _).sqrt
    (fun ω => by
      change |resolventWeight σ τ (damping ρ w ω.1 ω.2)| ≤ _
      have h := resolve_scalar t0 st (show 0 ≤ damping ρ w ω.1 ω.2 from Real.exp_nonneg _) (damping_le_one ..)
      rw [abs_of_nonneg h.1]; exact h.2.1) v

theorem resolved_rep (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0 ≤ τ) (st : τ<σ) (v : ModeSpace) :
    (fun ω => resolved ρ w t0 st v ω) =ᵐ[frequencyMeasure]
    (fun ω => Real.sqrt (resolventFactor σ τ (damping ρ w ω.1 ω.2))*v ω) := multiplier_rep ..

private theorem comparison_rep (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0 ≤ τ) (st : τ<σ) (v : ModeSpace) :
    (fun ω => comparison ρ w t0 st v ω) =ᵐ[frequencyMeasure]
    (fun ω => resolventWeight σ τ (damping ρ w ω.1 ω.2)*v ω) := multiplier_rep ..

private theorem resolved_inner (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0 ≤ τ) (st : τ<σ) (v g : ModeSpace) :
    ⟪resolved ρ w t0 st v,comparison ρ w t0 st g⟫ = ⟪attenuationMap ρ w v,g⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [resolved_rep ρ w t0 st v,comparison_rep ρ w t0 st g,attenuation_rep ρ w v] with ω hb hw ha
  have h := (resolve_scalar t0 st (show 0 ≤ damping ρ w ω.1 ω.2 from Real.exp_nonneg _) (damping_le_one ..)).2.2.2.2.1
  rw [hb,hw,ha]; simp only [attenuation,RCLike.inner_apply,conj_trivial]; linear_combination (g ω*v ω)*h

private theorem comparison_norm (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0 ≤ τ) (st : τ<σ) (g : ModeSpace) :
    (σ-τ)*‖comparison ρ w t0 st g‖^2 + τ*‖attenuationMap ρ w g‖^2=σ*‖g‖^2 := by
  let v := comparison ρ w t0 st g
  let u := attenuationMap ρ w g
  have i (z : ModeSpace) : Integrable (fun ω => inner ℝ (z ω) (z ω)) frequencyMeasure := L2.integrable_inner z z
  change (σ-τ)*‖v‖^2+τ*‖u‖^2=σ*‖g‖^2
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,L2.inner_def,
    ←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add ((i v).const_mul _) ((i u).const_mul _)]
  apply integral_congr_ae
  filter_upwards [comparison_rep ρ w t0 st g,attenuation_rep ρ w g] with ω hc ha
  have ys := (resolve_scalar t0 st (show 0 ≤ damping ρ w ω.1 ω.2 from Real.exp_nonneg _) (damping_le_one ..)).2.2.2.2.2
  dsimp only [v,u]; rw [hc,ha]
  simp only [RCLike.inner_apply,conj_trivial,attenuation]
  linear_combination (g ω)^2*ys+(τ*(g ω)^2)*(Real.sq_sqrt (show 0 ≤ damping ρ w ω.1 ω.2 from Real.exp_nonneg _))

/-- The finite low-block resolvent inequality controls the full SP response,
including the infinite coordinate tail. -/
theorem resolvent_sections (ρ : ℝ≥0) (w : Law) (H : ℕ) (a d : ℕ → ℝ)
    (d0 : ∀ i, 0 ≤ d i) {σ τ : ℝ} (t0 : 0 ≤ τ) (st : τ<σ)
    (major : ∀ i, a i ≤ τ + if i<H then d i else 0)
    (head : ∀ c : ℕ → ℝ, ‖∑ i ∈ Finset.range H, c i • (Real.sqrt (d i) • resolved ρ w t0 st (unitCoord i))‖^2 ≤
       (σ-τ)*∑ i ∈ Finset.range H, (c i)^2) (s : Finset ℕ) (g : ModeSpace) :
    (∑ i ∈ s, a i*(inner ℝ (attenuationMap ρ w (unitCoord i)) g)^2) ≤ σ*‖g‖^2 := by
  let F (i : ℕ) := (inner ℝ (attenuationMap ρ w (unitCoord i)) g)^2
  have f0 (i : ℕ) : 0 ≤ F i := sq_nonneg _
  have headBound := analysis_of_synthesis (Finset.range H) _ (sub_nonneg.mpr st.le) head (comparison ρ w t0 st g)
  simp only [real_inner_smul_left,mul_pow,Real.sq_sqrt (d0 _),resolved_inner] at headBound
  have tail := unitCoord_orthonormal.sum_inner_products_le (s := s) (attenuationMap ρ w g)
  simp only [Real.norm_eq_abs,sq_abs,←att_symmetric] at tail
  have upto : (∑ i ∈ s, (if i<H then d i else 0)*F i) ≤ ∑ i ∈ Finset.range H, d i*F i := by
    classical
    simp_rw [ite_mul,zero_mul,←Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ _; exact mul_nonneg (d0 _) (f0 _)
  calc
    _ ≤ ∑ i ∈ s, (τ+(if i<H then d i else 0))*F i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (major i) (f0 i)
    _ = τ*(∑ i ∈ s, F i)+∑ i ∈ s, (if i<H then d i else 0)*F i := by simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ τ*‖attenuationMap ρ w g‖^2+(σ-τ)*‖comparison ρ w t0 st g‖^2 :=
      add_le_add (mul_le_mul_of_nonneg_left tail t0) (upto.trans headBound)
    _ = _ := by rw [add_comm,comparison_norm]

end SurveyPropagation.Fourier
