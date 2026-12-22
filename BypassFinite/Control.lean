module
public import BypassFinite.Site
import all BypassFinite.Site
@[expose] public section


/-! The two endpoints of a segment share a positive slope. Interpolating
their form bounds at the actual height cancels the affine residual. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open ThreeSat.Tree (Process)
open ThreeSat.Mellin ThreeSat.Polarized ThreeSat.Reference ThreeSat.Coordinate
open scoped NNReal Classical Topology
noncomputable section

namespace BypassFinite

def Plan.Paid (d : Plan) (f t : ℝ) : Prop :=
  ∃ C : ℕ → ℕ → ℝ, d.Valid (fun _ => ratio t) C ∧
    d.charge (fun _ => ratio t) C ≤ d.Y * (knot t - f)

def Plan.Reach (d : Plan) (f : ℝ) : Prop :=
  ∀ (P : Process) [P.data.Bounds] (E : Experiment), E.prior = P.data.ν →
    E.Calibrated → inv E.warning ≤ 142/100 → H E.warning ≤ 21/1000 →
    height E.warning ≤ f + d.linear E.warning

def Segment (a b : ℝ) : Prop :=
  ∃ (d : Plan) (f : ℝ), d.J = 6 ∧ d.Reach f ∧ d.Paid f a ∧ d.Paid f b

theorem interpolate {P : Process} {E : Experiment} {a b Y : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a < b)
    (hlo : knot a ≤ height E.warning) (hhi : height E.warning ≤ knot b)
    (h₀ : β * value P E.warning a ≤ 4*E.cost - Y*(height E.warning - knot a))
    (h₁ : β * value P E.warning b ≤ 4*E.cost - Y*(height E.warning - knot b)) :
    FormControl P E := by
  let w := (height E.warning - knot a)/(knot b - knot a)
  have hd : 0 < knot b - knot a := by unfold knot; linarith only [hab]
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hlo) hd.le
  have hw' : w ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hhi _)
  have hc := sub_nonneg.mpr hw'
  have he : (1-w)*knot a+w*knot b = height E.warning := by
    have hm : w*(knot b-knot a) = height E.warning - knot a :=
      div_mul_cancel₀ _ hd.ne'
    linarith only [hm]
  let t := (1-w)*a+w*b
  have htk : knot t = height E.warning := by
    rw [← he]
    unfold t knot
    ring
  have ht : t ∈ Icc (0:ℝ) 1 := by
    refine ⟨add_nonneg (mul_nonneg hc ha.1) (mul_nonneg hw hb.1), ?_⟩
    exact (add_le_add (mul_le_of_le_one_right hc ha.2) (mul_le_of_le_one_right hw hb.2)).trans_eq
      (sub_add_cancel _ _)
  refine ⟨t,ht,htk.ge,?_⟩
  have hv : value P E.warning t = (1-w)*value P E.warning a+w*value P E.warning b := by
    unfold value t delta
    ring
  rw [hv]
  linarith only [mul_le_mul_of_nonneg_left h₀ hc, mul_le_mul_of_nonneg_left h₁ hw,
    congrArg (fun z => Y*z) he]

section
variable (hprice : PriceClaim) (hs : SharedClaim)
  {P : Process} [P.data.Bounds] (hg : Good coarse) (hv : BypassNext.Profile.verify den coarse = true)
  (ha : Reference.Accurate P.data.μ coarse (22/10^11))
  {E : Experiment} (hp : E.prior = P.data.ν) (h : E.Calibrated)
  (hiw : inv E.warning ≤ 142/100) (hle : H E.warning ≤ 21/1000)

include hprice hs hg hv ha hp h hiw hle

theorem at_knot {d : Plan} {t f : ℝ} (hj : d.J = 6) (hd : d.Reach f)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : d.Paid f t) :
    β * value P E.warning t ≤ 4*E.cost - d.Y*(height E.warning - knot t) := by
  obtain ⟨C,hvalid,hcost⟩ := hc
  have he := form_bound hprice hs hg hv ha hp h ht hj hvalid
  have hl := hd P E hp h hiw hle
  linarith only [he,hcost,mul_le_mul_of_nonneg_left hl hvalid.ypos.le]

theorem on_segment {a b : ℝ} (h₀ : a ∈ Icc (0:ℝ) 1) (h₁ : b ∈ Icc (0:ℝ) 1)
    (hab : a < b) (hc : Segment a b)
    (hlo : knot a ≤ height E.warning) (hhi : height E.warning ≤ knot b) :
    FormControl P E := by
  obtain ⟨d,f,hj,hd,hl,hr⟩ := hc
  exact interpolate h₀ h₁ hab hlo hhi
    (at_knot hprice hs hg hv ha hp h hiw hle hj hd h₀ hl)
    (at_knot hprice hs hg hv ha hp h hiw hle hj hd h₁ hr)

theorem control (s₀ : Segment 0 (27/64)) (s₁ : Segment (27/64) 1) : FormControl P E := by
  rcases le_total (height E.warning) (knot 0) with h0|h0
  · have hc := BypassNext.form_bound h hp (BypassNext.Profile.check hg hv ha)
    exact ⟨0,⟨le_rfl,zero_le_one⟩,h0,by simpa only [value,delta,mul_zero,zero_mul,add_zero] using hc⟩
  have hm : (27/64:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h1 : height E.warning ≤ knot 1 := by
    refine (BypassNext.height_le (E:=E.warning) (h.power 1)).trans ?_
    unfold knot
    linarith only [BypassNext.warning_mass hp hiw,hle]
  rcases le_total (height E.warning) (knot (27/64)) with hh|hh
  · exact on_segment hprice hs hg hv ha hp h hiw hle ⟨le_rfl,zero_le_one⟩ hm
      (by norm_num) s₀ h0 hh
  exact on_segment hprice hs hg hv ha hp h hiw hle hm ⟨zero_le_one,le_rfl⟩
    (by norm_num) s₁ hh h1

theorem low021_of_segments (s₀ : Segment 0 (27/64)) (s₁ : Segment (27/64) 1)
    {a : ℝ} (F : Frame)
    (hr : 2*(P.rate:ℝ) ≤ (1-1/30000)*β)
    (hl : 63/10 ≤ (P.rate:ℝ)) (he : (P.rate:ℝ) = 3*a/2)
    (hk : E.hidden ^ 2 ≤ 15*E.cost) :
    E.difference P.rate a ≤ -(8/10^6)*Gap.distance E^2 :=
  low_of_control F hr hl he hk hp h (control hprice hs hg hv ha hp h hiw hle s₀ s₁)

end
#print axioms low021_of_segments
end BypassFinite
