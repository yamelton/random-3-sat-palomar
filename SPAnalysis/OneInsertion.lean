module
public import SPAnalysis.ExpectedSite
import all SPAnalysis.ExpectedSite
public import SPAnalysis.InsertionKernel
import all SPAnalysis.InsertionKernel
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators NNReal

namespace SurveyPropagation.Fourier

def singleGround (p : Message) (n : ℕ) (t : ℝ) := density n t*feature n t p

private theorem ground_neg (p : Message) (n : ℕ) (t : ℝ) : singleGround p n t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (density_nonneg ..) (feature_nonpos ..)

theorem single_mode (p : Message) (n : ℕ) (a : Pair) :
    (∫ t, singleGround p n t*character n t a)=2*delta p (siteMode n) a := by
  have h := delta_integral (mode_integrable n) p a
  simp_rw [integral_mode,delta_modeIntegrand] at h
  rw [delta_scale] at h
  have eqn (t : ℝ) : 2*density n t*feature n t p*character n t a=2*(singleGround p n t*character n t a) := by unfold singleGround; ring
  simp_rw [eqn,integral_const_mul] at h
  linarith only [h]

def siteChange (p : Message) (z : Pair) := delta p (fun a => siteCost a.1 a.2) z

private theorem single_modes (p : Message) (z : Pair) :
    HasSum (fun n => ∫ t, singleGround p n t*character n t z)
      (2*(siteChange p z+Real.log (1-(p:ℝ)))) := by
  have hs := (delta_sum site_modes p z).mul_left 2
  have ha := affine_delta p z
  have eqn : delta p (fun z => siteCost z.1 z.2-affineCost z) z=siteChange p z+Real.log (1-(p:ℝ)) := by
    unfold siteChange delta at *; linarith only [ha]
  rw [eqn] at hs
  exact hs.congr_fun fun n => single_mode p n z

private theorem singleGround_int (p : Message) (n : ℕ) : Integrable (singleGround p n) := by
  cases n with
  | zero =>
    have eqn (t : ℝ) : feature 0 t p=Real.cos (t*logCost p)-1 := by
      simp [feature,mark,node,logCost,Complex.exp_re,Complex.mul_re,Complex.mul_im]
    change Integrable (fun t : ℝ => density 0 t*feature 0 t p)
    simpa only [eqn] using zero_density_integrable (logCost p)
  | succ n =>
    have i : Integrable (density (n+1)) := by simpa using weighted_density_integrable (n+1) 0 (by omega)
    have me : Measurable (fun t : ℝ => feature (n+1) t p) := by
      apply Measurable.sub _ measurable_const
      change Measurable (fun t : ℝ => (Complex.exp (node (n+1) t*(Real.log (1-(p:ℝ)):ℂ))).re)
      have nodec : Continuous (node (n+1)) := by
        have ne (t : ℝ) : node (n+1) t = (((n+1:ℕ):ℂ)/2)+(t:ℂ)*Complex.I := by
          apply Complex.ext <;> simp [node,Complex.div_ofNat_re,Complex.div_ofNat_im]
        rw [funext ne]; fun_prop
      fun_prop
    apply (i.mul_const 2).mono' (((density_meas _).mul me).aestronglyMeasurable)
    apply ae_of_all; intro t
    have h : ‖mark (node (n+1) t) p‖ ≤ 1 := norm_mode_le_one (z := node (n+1) t) (by dsimp [node]; positivity)
      (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor)
    have v := Complex.abs_re_le_norm (mark (node (n+1) t) p)
    change ‖density (n+1) t*feature (n+1) t p‖ ≤ density (n+1) t*2
    rw [norm_mul,Real.norm_of_nonneg (density_nonneg ..)]
    apply mul_le_mul_of_nonneg_left _ (density_nonneg ..)
    change |(mark (node (n+1) t) p).re-1| ≤ 2
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [v,h])

private theorem single_origin (p : Message) :
    HasSum (fun n => ∫ t, singleGround p n t) (2*Real.log (1-(p:ℝ))) := by
  let e : Factor := ⟨1,by norm_num,by norm_num⟩
  have ch (n : ℕ) (t : ℝ) : character n t (e,e)=1 := by simp [character,mode,e]
  have st : siteChange p (e,e)=0 := by
    unfold siteChange delta
    simp [Response.addMark,siteCost,normalizer,SurveyPropagation.insert,e]
  simpa only [ch,mul_one,st,zero_add] using single_modes p (e,e)

def meanSiteChange (ρ : ℝ≥0) (w : Law) (p : Message) :=
  ∫ z, siteChange p z ∂(Response.pairLaw ρ w : Measure Pair)

theorem insertion_spectrum (ρ : ℝ≥0) (w : Law) (p : Message) :
    HasSum (fun n => ∫ t, singleGround p n t*(damping ρ w n t-1)) (2*meanSiteChange ρ w p) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  let F (n : ℕ) (z : Pair) (t : ℝ) := singleGround p n t*character n t z
  have bound (n : ℕ) (z : Pair) (t : ℝ) : ‖F n z t‖ ≤ -singleGround p n t := by
    dsimp only [F]; rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos (ground_neg ..)]
    exact mul_le_of_le_one_right (neg_nonneg.mpr (ground_neg ..)) (char_bound ..)
  have ji (n : ℕ) : Integrable (Function.uncurry (F n)) (μ.prod volume) := by
    have gi := (singleGround_int p n).comp_snd μ
    have mc : Measurable (fun z : Pair × ℝ => character n z.2 z.1) := by
      simp only [character,pair_mode_real,fieldAmplitude,fieldDifference]; fun_prop
    exact gi.neg.mono' (gi.aestronglyMeasurable.mul mc.aestronglyMeasurable) (ae_of_all _ fun z => bound n z.1 z.2)
  have inn (n : ℕ) : Integrable (fun z => ∫ t : ℝ, F n z t) μ := (ji n).integral_prod_left
  have cmp (n : ℕ) : (∫ z, ‖∫ t : ℝ, F n z t‖ ∂μ) ≤ -(∫ t, singleGround p n t) := by
    rw [←integral_neg]
    have pt (z : Pair) : ‖∫ t : ℝ, F n z t‖ ≤ ∫ t, -singleGround p n t :=
      norm_integral_le_of_norm_le (singleGround_int p n).neg (ae_of_all _ (bound n z))
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono (inn n).norm (integrable_const (μ := μ) _) pt
  have sn := Summable.of_nonneg_of_le (fun n => integral_nonneg fun z => norm_nonneg (∫ t : ℝ, F n z t)) cmp (single_origin p).summable.neg
  have hs := hasSum_integral_of_summable_integral_norm inn sn
  have values (z : Pair) : (∑' n, ∫ t, F n z t)=2*(siteChange p z+Real.log (1-(p:ℝ))) := (single_modes p z).tsum_eq
  simp_rw [values,integral_const_mul] at hs
  have sci : Integrable (siteChange p) μ := by
    have meas : Measurable (siteChange p) := by unfold siteChange delta Response.addMark siteCost normalizer SurveyPropagation.insert; dsimp; fun_prop
    apply (integrable_const (μ := μ) (2*logCost p)).mono' meas.aestronglyMeasurable
    apply ae_of_all; intro z
    have plus := site_increment z.1 z.2 p
    have minus := site_increment z.2 z.1 p
    have sw (a b : Factor) : siteCost a b=siteCost b a := by unfold siteCost normalizer; congr 2; ring
    rw [sw (SurveyPropagation.insert z.2 p) _,sw z.2 z.1] at minus
    have form : siteChange p z=logCost (scaled p (root z.1 z.2))+logCost (scaled p (root z.2 z.1)) := by
      unfold siteChange delta; dsimp [Response.addMark]; linarith only [plus,minus]
    have le (a : Message) : logCost (scaled p a) ≤ logCost p := by
      unfold logCost; apply neg_le_neg; apply Real.log_le_log (sub_pos.mpr p.2.2)
      change _ ≤ 1-(p:ℝ)*(a:ℝ)
      linarith only [mul_le_of_le_one_right p.2.1 a.2.2.le]
    rw [form,Real.norm_of_nonneg (add_nonneg (logCost_nonneg _) (logCost_nonneg _))]
    linarith only [le (root z.1 z.2),le (root z.2 z.1)]
  rw [integral_add (f := siteChange p) (g := fun _ : Pair => Real.log (1-(p:ℝ))) sci (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul] at hs
  have inter (n : ℕ) : (∫ z, ∫ t : ℝ, F n z t ∂volume ∂μ)=∫ t, singleGround p n t*damping ρ w n t := by
    rw [integral_integral_swap (ji n)]
    congr 1; funext t
    dsimp only [F]; rw [integral_const_mul,pair_character]
  have h := hs.sub (single_origin p)
  rw [show 2*((∫ z, siteChange p z ∂μ)+Real.log (1-(p:ℝ)))-2*Real.log (1-(p:ℝ))=2*meanSiteChange ρ w p by unfold meanSiteChange; dsimp [μ]; ring] at h
  apply h.congr_fun
  intro n
  dsimp only
  rw [inter]
  have i : Integrable (fun t => singleGround p n t*damping ρ w n t) := by
    apply (singleGround_int p n).norm.mono' ((singleGround_int p n).aestronglyMeasurable.mul (damping_measurable ρ w n).aestronglyMeasurable)
    exact ae_of_all _ fun t => by change ‖singleGround p n t*damping ρ w n t‖ ≤ ‖singleGround p n t‖; rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ damping ρ w n t from Real.exp_nonneg _)]; exact mul_le_of_le_one_right (norm_nonneg _) (damping_le_one ..)
  rw [←integral_sub i (singleGround_int p n)]
  congr 1; funext t; ring

end SurveyPropagation.Fourier
