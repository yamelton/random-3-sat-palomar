module
public import MeasurePort
public import ThreeSat.Blind.Trace
import all ThreeSat.Blind.Trace
@[expose] public section


/-! Equality of all mixed moments determines the experiment, hence
the identity for a single insertion applies to arbitrary integrable tests. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


theorem law_ext {E D : Experiment} (hc : E.c = D.c) : E.law = D.law := by
  haveI : IsProbabilityMeasure (E.law.map embed) :=
    Measure.isProbabilityMeasure_map embed_m.aemeasurable
  haveI : IsProbabilityMeasure (D.law.map embed) :=
    Measure.isProbabilityMeasure_map embed_m.aemeasurable
  have he (Ω : Experiment) (m : Index) :
      (∫ p, Weak.mixed.funs m p ∂Ω.law.map embed) = Ω.c m.2 m.1 := by
    rw [integral_map embed_m.aemeasurable (Weak.mixed.cont _).measurable.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun p => mul_comm _ _
  have hw : E.law.map embed = D.law.map embed :=
    Weak.mixed.ext (fun i => by rw [he,he,hc])
  have ha := congrArg (Measure.map Extremum.restrict) hw
  have hr : Extremum.restrict ∘ embed = id := by
    funext p
    simp [Function.comp,Extremum.restrict,embed]
  simpa only [Measure.map_map restrict_m embed_m,hr,Measure.map_id] using ha

theorem experiment_ext {E D : Experiment} (hc : E.c = D.c) : E = D := by
  have hh := law_ext hc
  cases E
  cases D
  congr

theorem flip_ext {E D : Experiment} (hc : Info.flip E.c = Info.flip D.c) : E = D := by
  have he (Ω : Experiment) (n l : ℕ) : Info.flip (Info.flip Ω.c) n l = Ω.c n l :=
    ((mean_flip Ω.flip_mean n l).congr (g := Info.mixed n l)
      (fun p => flip_flip_pow n l (X p) (x p))).eq.symm
  exact experiment_ext (funext fun n => funext fun l =>
    by rw [← he E n l,← he D n l,hc])

def join (z : Duo) : Point :=
  (⟨1-pre z.1*pre z.2,
    sub_nonneg.mpr (mul_le_one₀ (pre_ok _).2 (pre_ok _).1.le (pre_ok _).2),
    sub_lt_self _ (mul_pos (pre_ok _).1 (pre_ok _).1)⟩,
  ⟨1-post z.1*post z.2,
    sub_nonneg.mpr (mul_le_one₀ (post_ok _).2 (post_ok _).1 (post_ok _).2),
    sub_le_self _ (mul_nonneg (post_ok _).1 (post_ok _).1)⟩)

@[fun_prop] theorem join_m : Measurable join := by
  unfold join
  apply Measurable.prodMk <;> apply Measurable.subtype_mk <;> fun_prop

theorem join_pre (z : Duo) : pre (join z) = pre z.1*pre z.2 := sub_sub_cancel _ _
theorem join_post (z : Duo) : post (join z) = post z.1*post z.2 := sub_sub_cancel _ _

def merge (E D : Experiment) : Experiment where
  law := (E.law.prod D.law).map join
  prob := Measure.isProbabilityMeasure_map join_m.aemeasurable
  finite := by
    rw [integrable_map_measure xGap_meas.aestronglyMeasurable join_m.aemeasurable]
    convert E.finite.mul_prod D.finite using 1
    funext z
    change (pre (join z))⁻¹ = (pre z.1)⁻¹ * (pre z.2)⁻¹
    rw [join_pre,mul_inv]

theorem merge_flip (E D : Experiment) (n l : ℕ) :
    Info.flip (merge E D).c n l = Info.flip E.c n l * Info.flip D.c n l := by
  rw [← ((merge E D).flip_mean _ _).eq,← ((E.flip_mean n l).prod (D.flip_mean n l)).eq]
  change (∫ p, powerGap n l p ∂(E.law.prod D.law).map join) = _
  rw [integral_map join_m.aemeasurable (powerGap_meas _ _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  change post (join z)^n*pre (join z)^l =
    post z.1^n*pre z.1^l*(post z.2^n*pre z.2^l)
  rw [join_pre,join_post,mul_pow,mul_pow]; ring

theorem blend_int {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {E D : Experiment} {g : Point → ℝ}
    (he : Integrable g E.law) (hd : Integrable g D.law) :
    (∫ p, g p ∂(blend E D ht).law) =
      (1-t)*(∫ p, g p ∂E.law)+t*(∫ p, g p ∂D.law) := by
  simp only [blend]
  rw [integral_add_measure (he.smul_measure ENNReal.ofReal_ne_top)
    (hd.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),ENNReal.toReal_ofReal ht.1,smul_eq_mul,smul_eq_mul]

theorem Trace.integral {E D Ω : Experiment} {r : ℝ≥0} (h : Trace E D Ω r) {g : Point → ℝ}
    (he : Integrable g (E.sign r).law) (hd : Integrable g (D.sign r).law)
    (hw : Integrable g (merge Ω E).law) (hu : Integrable g (merge Ω D).law) :
    (∫ p, g p ∂(D.sign r).law) - (∫ p, g p ∂(E.sign r).law) =
      (r:ℝ)*((∫ p, g p ∂(merge Ω D).law)-(∫ p, g p ∂(merge Ω E).law)) := by
  have ha : 0 < 1+(r:ℝ) := by positivity
  have ht : (r:ℝ)/(1+(r:ℝ)) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one ha).mpr (le_add_of_nonneg_left zero_le_one)⟩
  have hh : blend (D.sign r) (merge Ω E) ht = blend (E.sign r) (merge Ω D) ht := by
    apply flip_ext
    funext i j
    rw [blend_c,blend_c,flip_line,flip_line,merge_flip,merge_flip]
    field_simp [ha.ne']
    linarith only [h.diff i j]
  have hv := congrArg (fun A : Experiment => ∫ p, g p ∂A.law) hh
  dsimp only at hv
  rw [blend_int ht hd hw,blend_int ht he hu] at hv
  field_simp [ha.ne'] at hv
  linarith only [hv]

end ThreeSat.Blind

