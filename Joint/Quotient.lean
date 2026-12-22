module
public import Joint.Fields
import all Joint.Fields
public import Unified.ConcreteSiteRows
import all Unified.ConcreteSiteRows
public import Unified.Identification
import all Unified.Identification
public import Direct.Variational
import all Direct.Variational
@[expose] public section


/-! The intensity quotient of Theorem 1.1 and the minimizers of
Proposition 7.4. The intensity, products, site tangent, and ZeroSurvey
are from the published formalization. No estimates about the selected
survey are needed for the comparison with every intensity. -/
open Filter MeasureTheory Set
open scoped unitInterval Topology
noncomputable section

namespace Random3SAT.Joint
open Unified Unified.Quotient Unified.ConcreteSite

def R3 (w : Intensity) : ℝ :=
  (32/27) * ((∑' j : ℕ, (∫ p, (p:ℝ)^(j+1) ∂w.val) ^ ((3:ℝ)/2) / (j+1:ℝ)) /
    (background w).mean)^2

def Values : Set ℝ := {a | ∃ w : Intensity, w.val ≠ 0 ∧ a = R3 w}

def alphaVar : ℝ := sInf Values

theorem scale_sq : (scale 2)^2 = 32/27 := by
  rw [scale,mul_pow,← Real.rpow_mul_natCast (by positivity)]
  have he : gamma 2 * ((2:ℕ):ℝ) = ((3:ℕ):ℝ) := by norm_num [gamma]
  rw [he, Real.rpow_natCast]
  norm_num

theorem quotient_eq (w : Intensity) : site.quotient 2 w = R3 w := by
  have he : B 2 (moments w.val) =
      ∑' j : ℕ, (∫ p, (p:ℝ)^(j+1) ∂w.val) ^ ((3:ℝ)/2) / (j+1:ℝ) := by
    unfold B Bterm moments den
    rw [show gamma 2 = 3/2 by norm_num [gamma]]
  rw [Site.quotient,ratio,he,site_mean, mul_div_assoc, mul_pow,scale_sq]
  rfl

theorem values_eq : CandidateValues site 2 = Values := by
  ext a
  simp only [CandidateValues,Values,mem_setOf_eq,quotient_eq]

theorem trial_eq {r : ℝ} (hr : 0 ≤ r) (y : Literal) :
    site.trial (by decide : 0 < 2) r y = -trialScore r (law y) := by
  change (background (generated r y)).mean - ((2:ℕ):ℝ) * r * C 2 (moments y.val) = _
  rw [site_eq hr,clause_eq,trialScore,neg_sub]
  norm_num

theorem generated_ne {r : ℝ} (hr : 0 < r) (y : Literal) (hn : 0 < moments y.val 0) :
    (generated r y).val ≠ 0 := by
  apply (Site.nonzero_prod (by decide : 0 < 2) hr y).mpr
  exact fun h => hn.ne' (congrFun h 0)

theorem at_zero {r : ℝ} (hr : 0 < r) {y : Literal}
    (hy : ZeroSurvey site (by decide : 0 < 2) r y) :
    (generated r y).val ≠ 0 ∧ R3 (generated r y) = r :=
  ⟨(positive _).mp hy.positive,(quotient_eq _).symm.trans (product_zero hr hy.positive hy.score).symm⟩

theorem zero_law {r : ℝ} (hr : 0 < r) (y : Literal) :
    ZeroSurvey site (by decide : 0 < 2) r y ↔
      (0 < ∫ x, (x:ℝ) ∂(law y : Measure Message)) ∧
      (sides r (law y)).map output = (law y : Measure Message) ∧ Zero r (law y) := by
  constructor
  · intro h
    have hm := (Site.nonzero_prod (by decide : 0 < 2) hr y).mp (at_zero hr h).1
    have ha := admissible y hm
    have hi := site_of_clause ha.2 r
    have hs := (trial_eq hr.le y).symm.trans h.score
    have hz : trialScore r (law y) = 0 := neg_eq_zero.mp hs
    refine ⟨ha.1,?_,hi.1,ha.2,?_⟩
    · have he := (update_eq hr.le y).symm.trans (congrArg Subtype.val h.fixed)
      have ht := congrArg (Measure.map clip) he
      rw [Measure.map_map clip_meas embed_meas,show clip ∘ embed = id from funext clip_embed,
        Measure.map_id] at ht
      exact ht
    · unfold trialScore siteCost clauseCost at hz
      linarith only [hz]
  rintro ⟨hm,hf,hz⟩
  refine ⟨(positive _).mpr (generated_ne hr y ((first_eq y).symm ▸ hm)),?_,?_⟩
  · apply Subtype.ext
    have he := update_eq hr.le y
    rw [hf,law_map] at he
    exact he
  rw [trial_eq hr.le,Direct.trial_zero hz,neg_zero]

theorem candidate_le {r : ℝ} (h : Threshold r) (w : Intensity) (hw : w.val ≠ 0) :
    r ≤ R3 w := by
  rw [← quotient_eq]
  have hp := quotient_pos (by decide : 0 < 2) w hw
  obtain ⟨y,hy,hg⟩ := (firstzero (by decide : 0 < 2) hp).mp ⟨w,hw,le_rfl⟩
  rw [trial_eq hp.le] at hg
  exact upper_from_score hp (admissible y hy) (neg_nonneg.mp hg) h

def AllMinimizers (r : ℝ) : Prop :=
  ∀ w : Intensity, (w.val ≠ 0 ∧ R3 w = r) ↔
    ∃ y : Literal, ZeroSurvey site (by decide : 0 < 2) r y ∧ w = generated r y

theorem minimizers {r : ℝ} (h : Threshold r) : AllMinimizers r := by
  intro w
  constructor
  · rintro ⟨hw,he⟩
    have hq := (quotient_eq w).trans he
    obtain ⟨heq,hf,hz⟩ := minimizing (by decide : 0 < 2) w hw hq.symm
      (fun v hv => hq.trans_le ((candidate_le h v hv).trans_eq (quotient_eq v).symm))
    refine ⟨site.a w,⟨?_,hf,hz⟩,heq⟩
    rw [← heq]
    exact (positive w).mpr hw
  rintro ⟨y,hy,rfl⟩
  exact at_zero h.1 hy

theorem selected_minimizer {r : ℝ} (hr : 0 < r) {ν : Survey} (h : Hypotheses r ν) :
    ∃ y : Literal, law y = ν ∧ ZeroSurvey site (by decide : 0 < 2) r y ∧
      (generated r y).val ≠ 0 ∧ R3 (generated r y) = r := by
  obtain ⟨_,hf,hi,_,hz,hs,_⟩ := h
  obtain ⟨y,rfl⟩ := literal_of_inverse ν hi
  have hy := (zero_law hr y).mpr ⟨lt_trans (by norm_num) hs.1.1,hf,hz⟩
  exact ⟨y,rfl,hy,at_zero hr hy⟩

theorem attained {r : ℝ} (hr : Threshold r) {ν : Survey} (h : Hypotheses r ν) :
    IsLeast Values r ∧ alphaVar = r ∧ AllMinimizers r := by
  obtain ⟨y,_,_,hp,he⟩ := selected_minimizer hr.1 h
  have hl : IsLeast Values r := by
    refine ⟨⟨generated r y,hp,he.symm⟩,?_⟩
    rintro a ⟨w,hw,rfl⟩
    exact candidate_le hr w hw
  exact ⟨hl,hl.csInf_eq,minimizers hr⟩

end Random3SAT.Joint

