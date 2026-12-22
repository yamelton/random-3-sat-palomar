module
public import SPAnalysis.SiteModes
import all SPAnalysis.SiteModes
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators ComplexConjugate NNReal

namespace SurveyPropagation.Fourier

def delta (p : Message) (f : Pair → ℝ) (z : Pair) : ℝ :=
  f (Response.addMark true z p)+f (Response.addMark false z p)-2*f z

def feature (n : ℕ) (t : ℝ) (p : Message) : ℝ := (mark (node n t) p).re-1

theorem delta_scale (p : Message) (c : ℝ) (f : Pair → ℝ) (z : Pair) :
    delta p (fun a => c*f a) z=c*delta p f z := by unfold delta; ring

private theorem delta_sub_const (p : Message) (c : ℝ) (f : Pair → ℝ) (z : Pair) :
    delta p (fun a => f a-c) z=delta p f z := by unfold delta; ring

theorem delta_sum {f : ℕ → Pair → ℝ} {F : Pair → ℝ} (hs : ∀ z, HasSum (fun n => f n z) (F z))
    (p : Message) (z : Pair) : HasSum (fun n => delta p (f n) z) (delta p F z) :=
  ((hs _).add (hs _)).sub ((hs _).mul_left 2)

private theorem delta_integrable {f : ℝ → Pair → ℝ} (hi : ∀ z, Integrable (fun t => f t z))
    (p : Message) (z : Pair) : Integrable (fun t => delta p (f t) z) :=
  ((hi _).add (hi _)).sub ((hi _).const_mul 2)

theorem delta_integral {f : ℝ → Pair → ℝ} (hi : ∀ z, Integrable (fun t => f t z))
    (p : Message) (z : Pair) :
    delta p (fun z => ∫ t : ℝ, f t z) z = ∫ t : ℝ, delta p (f t) z := by
  have ha := hi (Response.addMark true z p)
  have hb := hi (Response.addMark false z p)
  dsimp only [delta]
  rw [←integral_add ha hb,←integral_const_mul]
  exact (integral_sub (ha.add hb) ((hi z).const_mul 2)).symm

private theorem mode_insert (a : Factor) (p : Message) (z : ℂ) :
    mode z (SurveyPropagation.insert a p) = mode z a*mark z p := by
  unfold mode SurveyPropagation.insert mark
  dsimp only
  rw [Real.log_mul a.2.1.ne' (sub_pos.mpr p.2.2).ne',Complex.ofReal_add,mul_add,Complex.exp_add]

theorem delta_character (n : ℕ) (t : ℝ) (p : Message) (z : Pair) :
    delta p (character n t) z = 2*feature n t p*character n t z := by
  simp only [delta,character,feature,Response.addMark,if_true,Bool.false_eq_true,if_false,mode_insert,
    map_mul,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem delta_modeIntegrand (n : ℕ) (t : ℝ) (p : Message) (z : Pair) :
    delta p (modeIntegrand n t) z = (2*density n t*feature n t p)*character n t z := by
  unfold modeIntegrand
  rw [delta_scale,delta_sub_const,delta_character]; ring

private theorem double_mode (n : ℕ) (t : ℝ) (p y : Message) (z : Pair) :
    delta p (delta y (modeIntegrand n t)) z =
      4*(density n t*character n t z*feature n t p*feature n t y) := by
  simp_rw [show delta y (modeIntegrand n t) = fun a => (2*density n t*feature n t y)*character n t a from funext (delta_modeIntegrand n t y)]
  rw [delta_scale,delta_character]; ring

def gramIntegrand (p y : Message) (n : ℕ) (t : ℝ) (z : Pair) : ℝ :=
  density n t*character n t z*feature n t p*feature n t y

theorem gram_integrable (p y : Message) (n : ℕ) (z : Pair) : Integrable (fun t => gramIntegrand p y n t z) := by
  have h := (delta_integrable (delta_integrable (mode_integrable n) y) p z).const_mul (1/4:ℝ)
  apply h.congr
  exact ae_of_all _ fun t => by dsimp only [Pi.smul_apply,smul_eq_mul,gramIntegrand]; rw [double_mode]; ring

theorem gram_mode (p y : Message) (n : ℕ) (z : Pair) :
    (∫ t : ℝ, gramIntegrand p y n t z)=delta p (delta y (siteMode n)) z := by
  have h := delta_integral (delta_integrable (mode_integrable n) y) p z
  have eqn (a : Pair) : (∫ t, delta y (modeIntegrand n t) a)=4*delta y (siteMode n) a := by
    rw [←delta_integral (mode_integrable n) y]
    simp_rw [integral_mode]
    exact delta_scale _ _ _ _
  simp_rw [eqn] at h
  rw [delta_scale] at h
  simp_rw [double_mode] at h
  rw [integral_const_mul] at h
  unfold gramIntegrand; linarith only [h]

theorem affine_delta (p : Message) (z : Pair) :
    delta p affineCost z= -Real.log (1-(p:ℝ)) := by
  simp only [delta,Response.addMark,affineCost,Bool.false_eq_true,if_true,if_false,SurveyPropagation.insert,
    Real.log_mul z.1.2.1.ne' (sub_pos.mpr p.2.2).ne',Real.log_mul z.2.2.1.ne' (sub_pos.mpr p.2.2).ne']
  ring

/-- The double insertion is the sum of its Fourier modes, with the whole-line
normalization. The affine part of the cost vanishes under the second difference. -/
theorem double_site (p y : Message) (z : Pair) :
    HasSum (fun n => ∫ t : ℝ, gramIntegrand p y n t z)
      (delta p (delta y (fun ab => siteCost ab.1 ab.2)) z) := by
  have h := delta_sum (delta_sum site_modes y) p z
  simp_rw [gram_mode]
  convert h using 1
  have single (a : Pair) : delta y (fun ab => siteCost ab.1 ab.2-affineCost ab) a =
      delta y (fun ab => siteCost ab.1 ab.2) a+Real.log (1-(y:ℝ)) := by
    have aff := affine_delta y a
    unfold delta at aff ⊢
    linarith only [aff]
  have eqn := funext single
  rw [eqn]; unfold delta; ring

private def unitFactor : Factor := ⟨1,by norm_num,by norm_num⟩

theorem two_at_origin (p y : Message) :
    delta p (delta y (fun ab => siteCost ab.1 ab.2)) (unitFactor,unitFactor) =
      -2*Real.log (1-(p:ℝ)*(y:ℝ)) := by
  simp only [delta,Response.addMark,Bool.false_eq_true,if_true,if_false,siteCost,normalizer,
    SurveyPropagation.insert,unitFactor,one_mul]
  ring_nf
  simp

theorem at_origin_series (p y : Message) :
    HasSum (fun n => ∫ t : ℝ, density n t*feature n t p*feature n t y)
      (-2*Real.log (1-(p:ℝ)*(y:ℝ))) := by
  have h := double_site p y (unitFactor,unitFactor)
  rw [two_at_origin] at h
  simpa [gramIntegrand,character,mode,unitFactor] using h

end SurveyPropagation.Fourier
