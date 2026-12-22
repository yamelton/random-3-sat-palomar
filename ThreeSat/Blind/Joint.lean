module
public import ThreeSat.Blind.Control
import all ThreeSat.Blind.Control
@[expose] public section


/-! The three inputs to one step and the total squared change of
their probabilities under refinement. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


abbrev Sample := Point × Duo

def observed (u : Sample) : Triple := (X u.1,post u.2.1,post u.2.2)
def background (u : Sample) : Joint := (u.1.1,liftPre u.2.1,liftPre u.2.2)

def trial (E Ω : Experiment) (r : ℝ≥0) :=
  (half E (diag E)).law.prod (Ω.law.prod (sideAvg E.warning r).law)

instance (E Ω : Experiment) (r : ℝ≥0) : IsProbabilityMeasure (trial E Ω r) := by
  unfold trial
  infer_instance

variable {E Ω : Experiment} {P : Process} {r : ℝ≥0}

theorem observed_mem (u : Sample) : observed u ∈ box :=
  ⟨Xr _,post_ok _,post_ok _⟩

theorem background_law (he : E.prior = P.data.ν)
    (hs : Trace (diag E.warning) E.warning Ω P.rate) :
    MeasurePreserving background (trial E Ω P.rate) P.data.joint := by
  have hh : MeasurePreserving Prod.fst (half E (diag E)).law P.data.ν :=
    ⟨measurable_fst,(half_prior (diag_prior E).symm).trans he⟩
  have ha : MeasurePreserving liftPre Ω.law P.data.μ :=
    ⟨liftPre_m,law_pre (hs.prior.trans (prior_diag he))⟩
  have hb : MeasurePreserving liftPre (sideAvg E.warning P.rate).law P.data.μ :=
    ⟨liftPre_m,law_pre (prior_avg he)⟩
  exact hh.prod (ha.prod hb)

theorem side_cost (h : E.Calibrated) (hs : Trace (diag E.warning) E.warning Ω r)
    (hu : (r:ℝ) ≤ 7) :
    Ω.explained + (sideAvg E.warning r).explained ≤ 28*E.explained := by
  have hd : ((diag E.warning).sign r).explained = 0 :=
    (diag_blind _).sign (diag_cal _) _
  have hn := E.explained_nonneg h
  have hh : (E.warning.sign r).explained ≤ 14*E.explained :=
    (sign_explained (h.power 1) r).trans ((mul_le_mul hu (warning_explained h)
      (E.warning.explained_nonneg (h.power 1)) (by norm_num)).trans_eq (by ring))
  have he := hs.explained.trans (max_le hh (hd.le.trans (mul_nonneg (by norm_num) hn)))
  rw [sideAvg,half_explained (sign_eq (diag_prior _) _),hd]
  linarith only [hn,hh,he]

theorem error_mean (h : E.Calibrated) (hs : Trace (diag E.warning) E.warning Ω r)
    (hu : (r:ℝ) ≤ 7) :
    ∃ c ≤ 29*E.explained,
      Mean (trial E Ω r) (fun u => error (dataTriple (background u)) (observed u)) c := by
  have hh := (half E (diag E)).explained_mean (half_cal h (diag_cal _) (diag_prior _).symm)
  have ha := Ω.explained_mean hs.cal
  have hb := (sideAvg E.warning r).explained_mean (half_cal ((diag_cal _).sign _)
    ((h.power 1).sign _) (sign_eq (diag_prior _) _))
  have hw := (hh.fst (Ω.law.prod (sideAvg E.warning r).law)).add
    (((ha.fst (sideAvg E.warning r).law).add (hb.snd Ω.law)).snd (half E (diag E)).law)
  refine ⟨_,?_,hw.congr ?_⟩
  · rw [half_explained (diag_prior E).symm,show (diag E).explained = 0 from diag_blind _]
    linarith only [E.explained_nonneg h,side_cost h hs hu]
  intro u
  change _ = (x u.1-X u.1)^2+(pre u.2.1-post u.2.1)^2+(pre u.2.2-post u.2.2)^2
  unfold post pre
  ring

theorem average_bound [P.data.Bounds] (he : E.prior = P.data.ν) :
    ∃ δ > 0, ∀ {D Ω : Experiment}, D.prior = P.data.ν → D.Calibrated →
      Trace (diag D.warning) D.warning Ω P.rate → D.explained ≤ δ →
      ∀ {t p : ℝ}, t ∈ Ico (0:ℝ) 1 → p ∈ Ico (0:ℝ) 1 →
      ∃ f : Sample → ℝ, ∃ d ≤ 78/1000, Mean (trial D Ω P.rate) f d ∧
        ∀ u, normalized t p (dataTriple (background u)) (observed u) ≤ f u := by
  obtain ⟨C,hC,h⟩ := control he
  refine ⟨1/(10000*C*29),by positivity,?_⟩
  intro D Ω hd hc hs hδ t p ht hp
  obtain ⟨g,a,ha,ha',hg⟩ := h ht hp
  obtain ⟨b,hb,hb'⟩ := error_mean hc hs P.upper
  have hw := background_law hd hs
  refine ⟨_,_,?_,(mean_pull hw.measurable hw.map_eq ha').add (hb'.scale C),
    fun u => hg _ _ (observed_mem u)⟩
  rw [le_div_iff₀ (by positivity)] at hδ
  linarith only [ha,hδ,mul_le_mul_of_nonneg_left hb hC.le]

end ThreeSat.Blind
