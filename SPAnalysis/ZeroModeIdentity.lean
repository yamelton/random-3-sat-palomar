module
public import SPAnalysis.ZeroModeSeries
import all SPAnalysis.ZeroModeSeries
public import SPAnalysis.FrequencyBaseline
import all SPAnalysis.FrequencyBaseline
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SurveyPropagation.Fourier

/-- Oscillations at distant fields fix the integration constant in the
singular mode. The limiting pair is used only along strictly positive fields. -/
theorem zero_cosine_coefficient (a b : Factor) (r : ℕ) :
    (((r:ℝ)+1)/4)*zeroIntegral r (fieldDifference (a,b)) =
    ((fieldShare a b)^(r+1)+(fieldShare b a)^(r+1)-1)/2 := by
  let e : Factor := ⟨1,by norm_num,by norm_num⟩
  let z (j : ℕ) : ℝ := 2*Real.pi*j
  let v (j : ℕ) : Factor := ⟨Real.exp (-z j),Real.exp_pos _,
    Real.exp_le_one_iff.mpr (by dsimp [z]; exact neg_nonpos.mpr (by positivity))⟩
  have diff (j : ℕ) : fieldDifference (e,v j)=z j := by simp [fieldDifference,e,v]
  have top : Tendsto z atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0<2*Real.pi)
  have vt : Tendsto (fun j => (v j:ℝ)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp top)
  have reg : Tendsto (fun j => fieldShare e (v j)) atTop (𝓝 1) := by
    simpa [fieldShare,e,Pi.div_def] using (tendsto_const_nhds (x:=(1:ℝ))).div ((tendsto_const_nhds (x:=(1:ℝ))).add vt) (by norm_num)
  have opp : Tendsto (fun j => fieldShare (v j) e) atTop (𝓝 0) := by
    simpa only [fieldShare_complement,sub_self] using (tendsto_const_nhds (x:=(1:ℝ))).sub reg
  have decay : Tendsto (fun j => zeroIntegral r (z j)) atTop (𝓝 0) := by
    have osc := real_oscillations _ (zero_coefficient_integrable r)
    convert osc using 1
    funext j; apply integral_congr_ae; filter_upwards [] with t
    dsimp [z]; rw [show t*(2*Real.pi*(j:ℝ))=2*Real.pi*(t*j) by ring]; ring
  let d : ℝ := (r:ℝ)+1
  let c : ℝ := 2*(1/2:ℝ)^(r+1)/d
  have eqn (j : ℕ) : zeroIntegral r (z j)-zeroIntegral r 0 =
      2*(fieldShare e (v j)^(r+1)/d+fieldShare (v j) e^(r+1)/d-c) := by
    simpa only [diff] using zero_cosine_difference e (v j) r
  have lim := (((reg.pow (r+1)).div_const d).add ((opp.pow (r+1)).div_const d)).sub_const c
  have rhs := lim.const_mul (2:ℝ)
  simp only [one_pow,zero_pow (Nat.succ_ne_zero r),zero_div,add_zero] at rhs
  have lhs := decay.sub_const (zeroIntegral r 0)
  have base := tendsto_nhds_unique (lhs.congr eqn) rhs
  have rel := zero_cosine_difference a b r
  change 0-zeroIntegral r 0=2*(1/d-c) at base
  change _=2*(_/d+_/d-c) at rel
  have norm : zeroIntegral r (fieldDifference (a,b)) =
      2*((fieldShare a b)^(r+1)+(fieldShare b a)^(r+1)-1)/d := by
    rw [mul_div_assoc,sub_div,add_div]; linarith only [base,rel]
  rw [norm]
  change d/4*(2*_/d) = _
  field_simp [(show 0<d by dsimp [d]; positivity).ne']
  <;> ring

end SurveyPropagation.Fourier
