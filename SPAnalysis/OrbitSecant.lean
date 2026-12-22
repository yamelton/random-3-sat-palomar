module
public import CertifiedDecision
public import SPAnalysis.SmallInput
import all SPAnalysis.SmallInput
public meta import SPAnalysis.SmallInput
public import SPAnalysis.Products
import all SPAnalysis.Products
public meta import SPAnalysis.Products
@[expose] public section


namespace SPA.Global
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
open ThreeBox

def curvatureRatio (i h j p : ℕ) : ℚ :=
  (((h:ℚ)-i)*((j:ℚ)-h))/(2*((i:ℚ)-p)^2)

def segmentTest (h : ℕ) : Bool :=
  let s := segments[h-1]!
  let l := orders[s.l]!
  let u := orders[s.u]!
  let p := orders[s.prior]!
  decide (s.l<64 ∧ s.u<64 ∧ s.prior<64 ∧
    (if s.l=s.u then l=h else
     p<l ∧ l<h ∧ h<u ∧ s.fromLeft=u-h ∧ s.fromRight=h-l ∧ s.length=u-l ∧
       qEncloses s.curvature (curvatureRatio l h u p)))

theorem segment_tests : ∀ j : Fin 256, segmentTest (j+1)=true := by record_decision

noncomputable section
open SurveyPropagation

def MomentBox (b : Box) (x : SurveyPropagation.Law) : Prop :=
  ∀ r < 64, (b[r]!).Contains (SurveyPropagation.moment x (orders[r]!))

theorem endpoint_upper (b : I) (hv : ok b=true) : (upperPt b).Contains b.upper := by
  simp [upperPt,hv,I.Contains,I.lower,I.upper]

theorem endpoint_lower (b : I) (hv : ok b=true) : (lowerPt b).Contains b.lower := by
  simp [lowerPt,hv,I.Contains,I.lower,I.upper]

/-- The 256 exact stored descriptors give an enclosure for every omitted
moment of any probability law whose 64 recorded moments lie in the box. -/
theorem orbit_interpolation {x : SurveyPropagation.Law} {b : Box} (hb : MomentBox b x) (j : Fin 256) :
    (interpolated b (segments[j.val]!)).Contains (SurveyPropagation.moment x (j.val+1)) := by
  let s := segments[j.val]!
  let h := j.val+1
  let l := orders[s.l]!
  let u := orders[s.u]!
  let p := orders[s.prior]!
  have q := segment_tests j
  simp only [segmentTest,decide_eq_true_eq,Nat.add_sub_cancel] at q
  change s.l<64 ∧ s.u<64 ∧ s.prior<64 ∧
    (if s.l=s.u then l=h else p<l ∧ l<h ∧ h<u ∧ s.fromLeft=u-h ∧ s.fromRight=h-l ∧
      s.length=u-l ∧ qEncloses s.curvature (curvatureRatio l h u p)) at q
  obtain ⟨il,iu,ip,q⟩ := q
  change (interpolated b s).Contains (SurveyPropagation.moment x h)
  by_cases same : s.l=s.u
  · rw [if_pos same] at q
    simpa only [interpolated,if_pos same,←q] using hb s.l il
  rw [if_neg same] at q
  obtain ⟨pl,lh,hu,A,B,D,curv⟩ := q
  let V := (SurveyPropagation.moment x l*(s.fromLeft:ℝ) + SurveyPropagation.moment x u*(s.fromRight:ℝ))/(s.length:ℝ)
  let C : ℝ := curvatureRatio l h u p
  have lev : 0 < s.length := D ▸ Nat.sub_pos_of_lt (lh.trans hu)
  have val := I.contains_overNat (I.contains_add (I.contains_scale (hb s.l il) s.fromLeft)
    (I.contains_scale (hb s.u iu) s.fromRight)) lev
  have cp : (s.curvature).Contains C := contains_of_q curv
  have em := I.contains_mul cp (endpoint_upper (b[s.prior]!) (I.valid_of_contains (hb s.prior ip)))
  let err := mul s.curvature (upperPt (b[s.prior]!))
  change err.Contains (C*(b[s.prior]!).upper) at em
  have L : (s.length:ℝ)=(u:ℝ)-l := by rw [D,Nat.cast_sub (lh.trans hu).le]
  have L0 : 0 < (s.length:ℝ) := by exact_mod_cast lev
  have cw : C=(((h:ℝ)-l)*((u:ℝ)-h))/(2*((l:ℝ)-p)^2) := by simp only [C,curvatureRatio,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  have posC : 0≤C := by
    rw [cw]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast lh.le)) (sub_nonneg.mpr (by exact_mod_cast hu.le))) (mul_nonneg (by norm_num) (sq_nonneg _))
  have sec := moment_secant x pl lh.le hu.le (lh.trans hu)
  have A' : (s.fromLeft:ℝ)=(u:ℝ)-h := by rw [A,Nat.cast_sub hu.le]
  have B' : (s.fromRight:ℝ)=(h:ℝ)-l := by rw [B,Nat.cast_sub lh.le]
  have mult : (s.length:ℝ)*V = ((u:ℝ)-h)*SurveyPropagation.moment x l+
      ((h:ℝ)-l)*SurveyPropagation.moment x u := by
    dsimp only [V]; rw [mul_comm,div_mul_cancel₀ _ L0.ne',A',B']; ring
  have diff : 0≤V-SurveyPropagation.moment x h ∧ V-SurveyPropagation.moment x h ≤ C*SurveyPropagation.moment x p := by
    obtain ⟨lo,hi⟩ := sec
    have E : ((u:ℝ)-l)*((h:ℝ)-l)*((u:ℝ)-h)/(2*((l:ℝ)-p)^2)*SurveyPropagation.moment x p=
      (s.length:ℝ)*(C*SurveyPropagation.moment x p) := by rw [L,cw]; ring
    rw [E] at hi
    rw [←L,←mult] at lo hi
    constructor
    · apply nonneg_of_mul_nonneg_right (a := (s.length:ℝ)) _ L0
      linarith only [lo]
    · apply (mul_le_mul_iff_right₀ L0).mp
      linarith only [hi]
  have diff' := diff.2.trans ((mul_le_mul_of_nonneg_left (hb s.prior ip).2 posC).trans em.2)
  have e : (⟨-err.hi,0⟩ : I).Contains (SurveyPropagation.moment x h-V) := by
    simp only [I.Contains,I.lower,I.upper,Int.cast_neg,neg_div,Int.cast_zero,zero_div]
    change -err.upper≤_ ∧ _
    constructor <;> linarith only [diff.1,diff']
  have out := I.contains_add val e
  change I.Contains _ (V+(SurveyPropagation.moment x h-V)) at out
  rw [add_sub_cancel] at out
  rw [interpolated,if_neg same,if_pos (I.valid_of_contains em)]
  exact I.contains_cap out 0 unit (by simpa using moment_nonneg x h)
    (by simpa [I.unit_pos.ne'] using (moment_antitone x (Nat.zero_le h)).trans_eq (show SurveyPropagation.moment x 0=1 by simp [SurveyPropagation.moment]))

end
end SPA.Global
