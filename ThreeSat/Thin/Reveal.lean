module
public import ThreeSat.Thin.Binomial
import all ThreeSat.Thin.Binomial
@[expose] public section


/-! A path from complete revelation to an arbitrary channel.
The conditional mean and the exact law of the prior are preserved. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree
open scoped ENNReal

def yes (p : Point) : Point := (p.1,⟨1,zero_le_one,le_refl _⟩)
def no (p : Point) : Point := (p.1,⟨0,le_refl _,zero_le_one⟩)

def reveal (t : ℝ) (p : Point) :=
  ENNReal.ofReal t • Measure.dirac p +
  ENNReal.ofReal (1-t) •
    (ENNReal.ofReal (x p) • Measure.dirac (yes p) +
    ENNReal.ofReal (1-x p) • Measure.dirac (no p))

@[fun_prop] theorem yes_meas : Measurable yes := by unfold yes; fun_prop
@[fun_prop] theorem no_meas : Measurable no := by unfold no; fun_prop
@[fun_prop] theorem reveal_meas (t : ℝ) : Measurable (reveal t) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hh : Measurable (fun p : Point => Measure.dirac p s) :=
    (Measure.measurable_coe hs).comp Measure.measurable_dirac
  simp only [reveal,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  exact (measurable_const.mul hh).add (measurable_const.mul
    (((x_meas.ennreal_ofReal).mul (hh.comp yes_meas)).add
    (((measurable_const.sub x_meas).ennreal_ofReal).mul (hh.comp no_meas))))

variable {E : Experiment} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)

theorem prior_reveal (E : Experiment) (ht : t ∈ Icc (0:ℝ) 1) :
    (E.law.bind (reveal t)).map Prod.fst = E.prior := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,Measure.bind_apply (measurable_fst hs)
    (reveal_meas _).aemeasurable,Experiment.prior,Measure.map_apply measurable_fst hs]
  have he (p : Point) :
      reveal t p (Prod.fst ⁻¹' s) = (Prod.fst ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) p := by
    have hu {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
        ENNReal.ofReal b + ENNReal.ofReal (1-b) = 1 := by
      rw [← ENNReal.ofReal_add hb.1 (sub_nonneg.mpr hb.2),add_sub_cancel,ENNReal.ofReal_one]
    by_cases hm : p.1 ∈ s
    · simp [reveal,Measure.dirac_apply',measurable_fst hs,yes,no,hm]
      rw [← mul_add,hu (Ico_subset_Icc_self (xr p)),mul_one,hu ht]
    · simp [reveal,Measure.dirac_apply',measurable_fst hs,yes,no,hm]
  simp_rw [he]
  simp [lintegral_indicator (measurable_fst hs)]

def path (E : Experiment) (ht : t ∈ Icc (0:ℝ) 1) : Experiment where
  law := E.law.bind (reveal t)
  prob := by
    constructor
    have hh := congrArg (fun μ : Measure Msg => μ Set.univ) (prior_reveal E ht)
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hh
  finite := by
    let f (z : Msg) := (1-z.val)⁻¹
    have hm : Measurable f := by unfold f; fun_prop
    have hh : Integrable f E.prior :=
      (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mpr E.finite
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      ((prior_reveal E ht).symm ▸ hh)

theorem path_b (E : Experiment) (ht : t ∈ Icc (0:ℝ) 1) (l : ℕ) :
    (path E ht).b l = E.b l := by
  rw [Experiment.b,show (path E ht).prior = E.prior from prior_reveal E ht]; rfl

theorem reveal_read (ht : t ∈ Icc (0:ℝ) 1) (p : Point) (f : Point → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂reveal t p) =
      ENNReal.ofReal (t*f p+(1-t)*(x p*f (yes p)+(1-x p)*f (no p))) := by
  have ha := ht.1
  have hb := sub_nonneg.mpr ht.2
  have hx := (xr p).1
  have hy := xp p
  have h₁ := hf (yes p)
  have h₂ := hf (no p)
  have h₃ := hf p
  simp only [reveal,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac,
    smul_eq_mul]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hx,ENNReal.ofReal_mul hy.le]


theorem path_c (E : Experiment) (ht : t ∈ Icc (0:ℝ) 1) (n l : ℕ) :
    (path E ht).c (n+1) l = t*E.c (n+1) l + (1-t)*E.b (l+1) := by
  let f := mixed (n+1) l
  have hf : Measurable f := mixed_meas _ _
  have hn (p : Point) : 0 ≤ f p := (mixed_range _ _ p).1
  have hr (p : Point) :
      x p*f (yes p)+(1-x p)*f (no p) = x p ^ (l+1) := by
    simp [f,mixed,yes,no,x,X,pow_succ']
  have he := ((E.c_mean (n+1) l).scale t).add ((E.b_mean (l+1)).scale (1-t))
  have hg (p : Point) : 0 ≤ t * f p + (1-t) * x p ^ (l+1) :=
    add_nonneg (mul_nonneg ht.1 (hn p)) (mul_nonneg (sub_nonneg.mpr ht.2)
      (pow_nonneg (xr _).1 _))
  apply (ENNReal.ofReal_eq_ofReal_iff ((path E ht).c_range _ _).1 (he.nonneg hg)).mp
  rw [← ((path E ht).c_mean (n+1) l).eq,← he.eq,
    ofReal_integral_eq_lintegral_ofReal ((path E ht).c_mean _ _).integrable
      (ae_of_all _ hn),ofReal_integral_eq_lintegral_ofReal he.integrable (ae_of_all _ hg)]
  change (∫⁻ y, ENNReal.ofReal (f y) ∂E.law.bind (reveal t)) = _
  rw [Measure.lintegral_bind (reveal_meas _).aemeasurable hf.ennreal_ofReal.aemeasurable]
  simp_rw [reveal_read ht _ f hn,hr]
  rfl

theorem path_cal (h : E.Calibrated) (ht : t ∈ Icc (0:ℝ) 1) :
    (path E ht).Calibrated := by
  intro l
  rw [path_b,path_c,h]
  ring

theorem path_hidden (E : Experiment) (ht : t ∈ Icc (0:ℝ) 1) :
    (path E ht).hidden = t*E.hidden := by
  rw [Experiment.hidden,path_b,path_c,Experiment.hidden]
  norm_num
  ring

theorem path_hard (E : Experiment) : (path E (left_mem_Icc.mpr zero_le_one)).Hard := by
  rw [Experiment.Hard,path_hidden,zero_mul]

theorem path_end (E : Experiment) : (path E (right_mem_Icc.mpr zero_le_one)).c = E.c := by
  funext n l
  cases n
  · rw [Experiment.c_zero,path_b,Experiment.c_zero]
  · simp [path_c]

theorem no_deficit (h : E.Calibrated) (he : E.Hard) (i l : ℕ) :
    E.deficit i l = 0 := by
  rw [Experiment.deficit,sub_eq_zero,Experiment.c,Experiment.c]
  apply integral_congr_ae
  filter_upwards [(E.hard_iff h).mp he] with p hp
  rcases hp with hp|hp <;> simp [mixed,hp]

end ThreeSat.Thin
