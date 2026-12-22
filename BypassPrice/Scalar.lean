module
public import BypassFinite.Spec
import all BypassFinite.Spec
@[expose] public section


/-! A scalar lower bound on the residual. Raising the moment cap
while preserving the difference of squares can only lower the price.
A witness then bounds the resulting polynomial on the unit interval. -/

open Finset ThreeSat ThreeSat.Stability ThreeSat.Info
noncomputable section
namespace BypassFinite
namespace Dual

set_option maxHeartbeats 420000
set_option maxRecDepth 8192

theorem price_nn {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ price b c := by
  unfold price
  positivity

theorem enlarge {b c a v : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha : 0 < a) (hv : 0 ≤ v) (hba : b ≤ a) (hcv : c ≤ v)
    (hd : a^2-v^2 = b^2-c^2) : price a v ≤ price b c := by
  have hr : (a+2*v)*(b+c)^2 ≤ (b+2*c)*(a+v)^2 := by
    apply sub_nonneg.mp
    rw [show (b+2*c)*(a+v)^2 - (a+2*v)*(b+c)^2 =
         (b+2*c)*((a-b)+(v-c))^2 + (b+c)*((b+3*c)*(a-b)+2*c*(v-c)) by ring]
    have h₁ := sub_nonneg.mpr hba
    have h₂ := sub_nonneg.mpr hcv
    positivity
  have he : (a+v)^2*(a-v)^2=(b+c)^2*(b-c)^2 := by
    rw [← mul_pow,← mul_pow,← sq_sub_sq,← sq_sub_sq,hd]
  apply (mul_le_mul_iff_right₀ (show 0 < (a+v)^2 by positivity)).mp
  calc
    _ = (a+2*v)*((a+v)^2*(a-v)^2)/3 := by unfold price;ring
    _ = ((a+2*v)*(b+c)^2)*(b-c)^2/3 := by rw [he];ring
    _ ≤ ((b+2*c)*(a+v)^2)*(b-c)^2/3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) (by norm_num)
    _ = _ := by unfold price;ring

def u (t : ℝ) := t*(2-t)

theorem tangent {L K C s t : ℝ} (h : Witness L K C s)
    (hL : 1 ≤ L) (ht : 0 ≤ t) (hu : t ≤ 1) :
    K*u t - C ≤ 4*t^2*(1-2*t/3) - L*(u t)^2 := by
  obtain ⟨_,_,hq,hq',h₀,h₁⟩ := h
  have ht' := sub_nonneg.mpr hu
  have hp : 0 ≤ L := by linarith
  have hq₂ : 0 ≤ qzero L s + (4*L-8/3-2*L*s)*t - L*t^2 := by
    rw [show qzero L s + (4*L-8/3-2*L*s)*t - L*t^2 =
        (1-t)*qzero L s + t*(qzero L s+3*L-8/3-2*L*s) + L*t*(1-t) by ring]
    exact add_nonneg (add_nonneg (mul_nonneg ht' hq) (mul_nonneg ht hq'))
      (mul_nonneg (mul_nonneg hp ht) ht')
  have hf : 0 ≤ 4*t^2*(1-2*t/3) - L*(u t)^2 - kappa L s*u t + s^2*qzero L s := by
    rw [show 4*t^2*(1-2*t/3) - L*(u t)^2 - kappa L s*u t + s^2*qzero L s =
        (t-s)^2 * (qzero L s + (4*L-8/3-2*L*s)*t - L*t^2) by
          unfold u kappa qzero
          ring]
    exact mul_nonneg (sq_nonneg _) hq₂
  have hpos : 0 ≤ u t := mul_nonneg ht (by linarith)
  have hneg : 0 ≤ 1-u t := by rw [show 1-u t=(1-t)^2 by unfold u;ring];exact sq_nonneg _
  have hx := mul_le_mul_of_nonneg_left h₀ hneg
  have hy := mul_le_mul_of_nonneg_left h₁ hpos
  linarith only [hf,hx,hy]

theorem normalized {a v L z K C s : ℝ} (hw : Witness L K C s)
    (ha : 0 < a) (hv : 0 ≤ v) (hle : v ≤ a) (hL : 1 ≤ L) (hz : z*a ≤ L) :
    K*a*(a^2-v^2) - a^3*C ≤ 4*price a v - z*(a^2-v^2)^2 := by
  let t := 1-v/a
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀ ha).mpr (by simpa using hle))
  have hu : t ≤ 1 := sub_le_self _ (div_nonneg hv ha.le)
  have ht' : v = a*(1-t) := by
    simp only [t,sub_sub_cancel]
    field_simp
  have he : a^2-v^2 = a^2*u t := by rw [ht']; unfold u; ring
  have hp : price a v = a^3*t^2*(1-2*t/3) := by rw [ht']; unfold price; ring
  have h₁ := mul_le_mul_of_nonneg_left (tangent hw hL ht hu) (show 0 ≤ a^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hz (show 0 ≤ a^3*(u t)^2 by positivity)
  rw [he,hp]
  linarith only [h₁,h₂]

theorem residual {a b c L z K C s : ℝ} (hw : Witness L K C s)
    (ha : 0 < a) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hL : 1 ≤ L) (hz : z*a ≤ L) :
    K*a*(b^2-c^2) - a^3*C ≤ 4*price b c - z*(b^2-c^2)^2 := by
  let v := Real.sqrt (a^2-(b^2-c^2))
  have hb : 0 ≤ b := hc.trans hcb
  have hx : c^2 ≤ a^2-(b^2-c^2) := by
    linarith only [pow_le_pow_left₀ hb hba 2]
  have hnn := (sq_nonneg c).trans hx
  have hcv : c ≤ v := (Real.le_sqrt hc hnn).mpr hx
  have hv := hc.trans hcv
  have hva : v ≤ a := (Real.sqrt_le_iff).mpr ⟨ha.le,sub_le_self _
    (sub_nonneg.mpr (pow_le_pow_left₀ hc hcb 2))⟩
  have hd : a^2-v^2 = b^2-c^2 := by unfold v;rw [Real.sq_sqrt hnn,sub_sub_cancel]
  have h₁ := enlarge hb hc ha hv hba hcv hd
  have h₂ := normalized hw ha hv hva hL hz
  rw [hd] at h₂
  exact h₂.trans (sub_le_sub (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤4)) le_rfl)

#print axioms residual
end Dual
end BypassFinite
