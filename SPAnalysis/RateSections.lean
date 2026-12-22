module
public import SPAnalysis.OperatorBridge
import all SPAnalysis.OperatorBridge
public import SPAnalysis.GramBound
import all SPAnalysis.GramBound
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace SurveyPropagation.Fourier

private theorem weighted_norm (r : ℝ≥0) (w : Law) (f : ModeSpace) :
    Integrable (fun z => damping r w z.1 z.2*(f z)^2) frequencyMeasure ∧
    (∫ z,damping r w z.1 z.2*(f z)^2 ∂frequencyMeasure)=‖attenuationMap r w f‖^2 := by
  let g := attenuationMap r w f
  have eqn : (fun z => inner ℝ (g z) (g z))=ᵐ[frequencyMeasure] (fun z => damping r w z.1 z.2*(f z)^2) := by
    filter_upwards [attenuation_rep r w f] with z hz
    dsimp only [g]; rw [hz]
    simp only [RCLike.inner_apply,conj_trivial,←sq,mul_pow,attenuation,Real.sq_sqrt (show 0≤damping r w z.1 z.2 from Real.exp_nonneg _)]
  refine ⟨(L2.integrable_inner (𝕜:=ℝ) g g).congr eqn,?_⟩
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]; exact integral_congr_ae eqn.symm

def rateLoss (a b : ℝ≥0) := ((a:ℝ)+(b:ℝ))^2/(4*(a:ℝ)*b)
def RateFrame (ρ : ℝ≥0) (w : Law) (W : ℕ → ℝ) (q : ℝ) :=
  ∀ (s : Finset ℕ) (g : ModeSpace),
    (∑ i ∈ s,((ρ:ℝ)*W i)*(inner ℝ (attenuationMap ρ w (unitCoord i)) g)^2)≤q*‖g‖^2

/-- With the coordinate weights held fixed, increasing the intensity can
only decrease the optimal frame bound. This lets a single Gram test use
the lower end of a density interval for damping and the upper end for weights. -/
theorem fixed_weight_frame_antitone (w : Law) {a b : ℝ≥0} (ab : a≤b)
    (W : ℕ → ℝ) (w0 : ∀ i,0≤W i) {q : ℝ} (q0 : 0≤q)
    (left : ∀ (s : Finset ℕ) (g : ModeSpace),
      (∑ i ∈ s,W i*(inner ℝ (attenuationMap a w (unitCoord i)) g)^2)≤q*‖g‖^2)
    (s : Finset ℕ) (g : ModeSpace) :
      (∑ i ∈ s,W i*(inner ℝ (attenuationMap b w (unitCoord i)) g)^2)≤q*‖g‖^2 := by
  let V (i : ℕ) : ModeSpace := Real.sqrt (W i) • unitCoord i
  have repr (t : ℝ≥0) (z : ModeSpace) :
      (∑ i ∈ s,(inner ℝ (attenuationMap t w (V i)) z)^2) =
        ∑ i ∈ s,W i*(inner ℝ (attenuationMap t w (unitCoord i)) z)^2 := by
    simp only [V,map_smul,real_inner_smul_left,mul_pow,Real.sq_sqrt (w0 _)]
  have lower (z : ModeSpace) := (repr a z).le.trans (left s z)
  have mono (f : ModeSpace) : ‖attenuationMap b w f‖^2 ≤ ‖attenuationMap a w f‖^2 := by
    rw [←(weighted_norm b w f).2,←(weighted_norm a w f).2]
    exact integral_mono (weighted_norm b w f).1 (weighted_norm a w f).1 fun z =>
      mul_le_mul_of_nonneg_right (damping_rate_antitone w z.1 z.2 ab) (sq_nonneg _)
  rw [←repr]
  apply analysis_of_synthesis s _ q0 _ g
  intro c
  have h := mono (∑ i ∈ s,c i • V i)
  simp only [map_sum,map_smul] at h
  exact h.trans (synthesis_of_analysis s _ q0 lower c)

/-- Interpolation in the actual Poisson intensity. Duality converts endpoint
frame bounds to estimates on the same test vector at both intensities. -/
theorem rate_frame_between (w : Law) {a b u v : ℝ≥0} (ha : 0<a) (hb : 0<b) (uv : u+v=1)
    (W : ℕ → ℝ) (w0 : ∀ i,0≤W i) {σ : ℝ} (sp : 0≤σ)
    (left : RateFrame a w W σ) (right : RateFrame b w W σ) :
    RateFrame (u*a+v*b) w W (rateLoss a b*σ) := by
  let r := u*a+v*b
  have ha' : 0<(a:ℝ) := ha
  have hb' : 0<(b:ℝ) := hb
  have rp : 0<(r:ℝ) := by
    have h : min a b≤r := calc
      min a b = u*min a b+v*min a b := by rw [←add_mul,uv,one_mul]
      _ ≤ r := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)) (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity))
    exact lt_of_lt_of_le (lt_min ha hb) h
  have qp : 0≤rateLoss a b*σ := mul_nonneg (by unfold rateLoss; positivity) sp
  intro s g
  let V (j : ℕ) : ModeSpace := Real.sqrt (W j) • unitCoord j
  let T := fun t : ℝ≥0 => attenuationMap t w
  have representation (t : ℝ≥0) (g : ModeSpace) :
      (∑ i ∈ s,((t:ℝ)*W i)*(inner ℝ (T t (unitCoord i)) g)^2)=(t:ℝ)*∑ i ∈ s,(inner ℝ (T t (V i)) g)^2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    simp only [V,map_smul,real_inner_smul_left,mul_pow,Real.sq_sqrt (w0 i),mul_assoc]
  have endpoint (t : ℝ≥0) (tp : 0<(t:ℝ)) (test : RateFrame t w W σ) (c : ℕ → ℝ) :
      (t:ℝ)*‖T t (∑ i ∈ s,c i • V i)‖^2≤σ*∑ i ∈ s,(c i)^2 := by
    have h (z : ModeSpace) : (∑ i ∈ s,(inner ℝ (T t (V i)) z)^2)≤(σ/t)*‖z‖^2 := by
      have p := test s z; rw [representation] at p
      calc _ ≤ (σ*‖z‖^2)/t := (le_div_iff₀ tp).mpr (by linarith only [p])
           _ = _ := by ring
    have val := synthesis_of_analysis s (fun i => T t (V i)) (div_nonneg sp tp.le) h c
    have tmp := mul_le_mul_of_nonneg_left val tp.le
    simp only [map_sum,map_smul]
    exact tmp.trans_eq (by field_simp)
  have middle (c : ℕ → ℝ) :
      ‖∑ i ∈ s,c i • T r (V i)‖^2≤(rateLoss a b*σ/r)*∑ i ∈ s,(c i)^2 := by
    let f := ∑ i ∈ s,c i • V i
    have ep (t : ℝ≥0) (p : 0<(t:ℝ)) (test : RateFrame t w W σ) :
        (t:ℝ)*(∫ z,damping t w z.1 z.2*(f z)^2 ∂frequencyMeasure)≤σ*∑ i ∈ s,(c i)^2 := by
      rw [(weighted_norm t w f).2]; exact endpoint t p test c
    have z := damping_integral_between frequencyMeasure w Prod.fst Prod.snd (fun z => (f z)^2) (fun _ => sq_nonneg _)
      ha hb uv (mul_nonneg sp (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (fun t => (weighted_norm t w f).1)
      (ep a ha' left) (ep b hb' right)
    rw [(weighted_norm (u*a+v*b) w f).2] at z
    change (r:ℝ)*‖T r f‖^2≤rateLoss a b*(σ*∑ i ∈ s,(c i)^2) at z
    have z' := (le_div_iff₀ rp).mpr (by linarith only [z] : ‖T r f‖^2*(r:ℝ)≤rateLoss a b*(σ*∑ i ∈ s,(c i)^2))
    simpa only [f,map_sum,map_smul] using z'.trans_eq (by ring)
  have h := analysis_of_synthesis s (fun i => T r (V i)) (div_nonneg qp rp.le) middle g
  rw [representation]
  apply (mul_le_mul_of_nonneg_left h rp.le).trans_eq
  field_simp

end SurveyPropagation.Fourier
