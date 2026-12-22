module
public import ThreeSat.Blind.TwoSigns
import all ThreeSat.Blind.TwoSigns
@[expose] public section


/-! A calibrated stationary experiment satisfies an exact positive
equation for its generating function. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


variable {E Ω : Experiment} {P : Process} {t p : ℝ}

theorem prior_diag (hp : E.prior = P.data.ν) :
    ((diag E.warning).sign P.rate).prior = P.data.μ.map lack :=
  (sign_eq (diag_prior _) _).trans (Experiment.field_prior hp)

theorem prior_avg (hp : E.prior = P.data.ν) :
    (sideAvg E.warning P.rate).prior = P.data.μ.map lack :=
  (half_prior (sign_eq (diag_prior _) P.rate)).trans (prior_diag hp)

theorem update_diag (hp : E.prior = P.data.ν) :
    update ((diag_cal E.warning).sign P.rate) (prior_diag hp) = diag E := by
  let A := (diag E.warning).sign P.rate
  have ha : A.Calibrated := (diag_cal _).sign _
  have hb : A.Blind := (diag_blind _).sign (diag_cal _) _
  have he := (A.blind_iff ha).mp hb
  let D := update ha (prior_diag hp)
  have hc : D.Calibrated := update_cal _ _
  have hw : D.prior = E.prior := (update_prior ha (prior_diag hp)).trans hp.symm
  have hD : D.Blind := by
    refine (D.blind_iff hc).mpr ?_
    have hh : ∀ᵐ z ∂A.law.prod A.law, X (output z) = x (output z) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
        Measure.quasiMeasurePreserving_snd.ae he] with z hz hz'
      change y z = baseU z
      rw [y,baseU_eq,post,pre,Z,z0_eq,hz,hz']
    exact (ae_map_iff output_m.aemeasurable (measurableSet_eq_fun X_meas x_meas)).mpr
      ((withDensity_absolutelyContinuous _ _).ae_le hh)
  change D = _
  apply experiment_ext
  funext n l
  rw [diag_c,Experiment.b,← hw,← Experiment.b,← (D.b_mean _).eq,Experiment.c]
  apply integral_congr_ae
  filter_upwards [(D.blind_iff hc).mp hD] with z hz
  rw [Info.mixed,hz,pow_add]

theorem relation (h : E.Calibrated) (he : E.prior = P.data.ν)
    (hf : (Extremum.next h he).c = E.c)
    (hs : Trace (diag E.warning) E.warning Ω P.rate)
    (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1) :
    Mean (Ω.law.prod (sideAvg E.warning P.rate).law)
      (fun z => (P.rate:ℝ)*both (incTest E.warning) t p z) (incTest E t p) := by
  have hw := pay_read ht hp ((h.power 1).sign _) (Experiment.field_prior he)
  change payout false t p (E.warning.sign P.rate) (E.warning.sign P.rate) =
    read (Extremum.next h he) t p at hw
  rw [experiment_ext hf] at hw
  have hu := pay_read ht hp ((diag_cal _).sign _) (prior_diag he)
  rw [update_diag he] at hu
  rw [incTest,← hw,← hu]
  exact both_mean ht hp (h.power 1) hs

end ThreeSat.Blind
