module
public import MeasurePort
public import ThreeSat.Blind.Merge
import all ThreeSat.Blind.Merge
public import ThreeSat.Extremum.Stationary
import all ThreeSat.Extremum.Stationary
@[expose] public section


/-! The diagonal experiment and the size of the departure from it. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def reset (p : Point) : Point := (p.1,Weak.closedMsg p.1)
@[fun_prop] theorem reset_m : Measurable reset := by unfold reset; fun_prop

def diag (E : Experiment) : Experiment where
  law := E.law.map reset
  prob := Measure.isProbabilityMeasure_map reset_m.aemeasurable
  finite := (integrable_map_measure xGap_meas.aestronglyMeasurable reset_m.aemeasurable).mpr E.finite

theorem diag_prior (E : Experiment) : (diag E).prior = E.prior := by
  change (E.law.map reset).map Prod.fst = _
  rw [Measure.map_map measurable_fst reset_m]; rfl

theorem diag_c (E : Experiment) (i j : ℕ) : (diag E).c i j = E.b (i+j) := by
  change (∫ p, Info.mixed i j p ∂E.law.map reset) = _
  rw [integral_map reset_m.aemeasurable (mixed_meas _ _).aestronglyMeasurable,
    ← (E.b_mean _).eq]
  exact integral_congr_ae (ae_of_all _ fun p => (pow_add (x p) i j).symm)

theorem diag_cal (E : Experiment) : (diag E).Calibrated := by
  intro l
  rw [diag_c,Experiment.b,Experiment.b,diag_prior,add_comm 1]

theorem diag_blind (E : Experiment) : (diag E).Blind := by
  rw [Experiment.Blind,Experiment.explained,diag_c,Experiment.b,Experiment.b,diag_prior]
  simp

theorem diag_warning (E : Experiment) : (diag E).warning = diag E.warning := by
  apply experiment_ext
  funext i j
  rw [Experiment.warning_c,diag_c,diag_c,Experiment.warning,Experiment.power_b]

def half (E D : Experiment) := blend E D (show 1/2 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)

theorem half_int {E D : Experiment} {g : Point → ℝ} (he : Integrable g E.law)
    (hd : Integrable g D.law) :
    (∫ p, g p ∂(half E D).law) = ((∫ p, g p ∂E.law)+(∫ p, g p ∂D.law))/2 := by
  unfold half
  rw [blend_int _ he hd]
  ring

theorem half_prior {E D : Experiment} (hp : E.prior = D.prior) : (half E D).prior = E.prior :=
  blend_prior hp _

theorem half_cal {E D : Experiment} (h : E.Calibrated) (d : D.Calibrated)
    (hp : E.prior = D.prior) : (half E D).Calibrated := blend_cal h d hp _

theorem half_explained {E D : Experiment} (hp : E.prior = D.prior) :
    (half E D).explained = (E.explained+D.explained)/2 := by
  unfold Experiment.explained
  rw [Experiment.b,half_prior hp,Experiment.b,Experiment.b,hp]
  unfold half
  rw [blend_c,Thin.line]
  ring

theorem warning_explained {E : Experiment} (h : E.Calibrated) :
    E.warning.explained ≤ 2*E.explained := by
  have he : E.b 2 ≤ 1 := (E.c_zero 2) ▸ (E.c_range 0 2).2
  have hh := mul_le_mul_of_nonneg_right
    (show E.c 2 0 + E.b 2 ≤ 2 by linarith only [he,(E.c_range 2 0).2])
    (E.explained_nonneg h)
  rw [Experiment.explained,Experiment.warning_c,Experiment.warning,Experiment.power_b]
  unfold Experiment.explained at *
  norm_num
  linarith only [hh]

theorem sign_explained {E : Experiment} (h : E.Calibrated) (r : ℝ≥0) :
    (E.sign r).explained ≤ (r:ℝ)*E.explained := by
  have hb : Info.flip E.c 2 0 ≤ 1 := by
    apply (E.flip_mean 2 0).mono (Mean.const _ 1)
    intro p
    rw [powerGap,pow_zero,mul_one]
    exact pow_le_one₀ (post_ok _).1 (post_ok _).2
  let a := (r:ℝ)*(Info.flip E.c 2 0-1)
  let d := (r:ℝ)*E.explained
  have ha : exp a ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos r.2 (sub_nonpos.mpr hb))
  have hd : 0 ≤ d := mul_nonneg r.2 (E.explained_nonneg h)
  have he : a-d = (r:ℝ)*(Info.flip E.c 0 2-1) := by
    unfold a d
    rw [Experiment.flip_explained h]; ring
  rw [Experiment.flip_explained (h.sign _),Experiment.sign_flip,Experiment.sign_flip,
    ← he,sub_eq_add_neg a d,Real.exp_add]
  have hw := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (Real.exp_pos a).le
  change exp a - exp a * exp (-d) ≤ d
  linarith only [hw,mul_le_of_le_one_left hd ha]

end ThreeSat.Blind

