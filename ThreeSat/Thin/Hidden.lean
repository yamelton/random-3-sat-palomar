module
public import ThreeSat.Thin.Projection
import all ThreeSat.Thin.Projection
@[expose] public section


/-! Estimates along the interpolation, including the inverse moment
of one sign obtained from the fixed point equation. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree
variable {E : Experiment} {P : Process} {t : ℝ}

theorem inverse_le [P.data.Bounds] (hp : E.prior = P.data.μ.map lack) : inverse P ≤ 13 := by
  have hh : Mean P.data.μ (fun a => a.val⁻¹) (inverse P) := by
    refine Mean.of_int ?_
    rw [← law_pre hp,integrable_map_measure (Measurable.aestronglyMeasurable
      (by fun_prop)) liftPre_m.aemeasurable]
    exact E.finite
  have he := (Mean.const P.data.law 1).add
    (P.data.mean_field.prod (hh.sub (Mean.const P.data.μ 1)))
  have ha : 1 + avg P.data.μ * (inverse P - 1) ≤ 14/3 := by
    refine le_trans (he.mono (Mean.of_int P.data.inv_int) fun p => le_of_eq ?_) P.data.inv_le
    rw [U,one_sub_root p.1.2 p.2.2,inv_div]
    unfold Stability.norm
    field_simp [p.2.2.1.ne']
    ring
  have hl := P.data.fields.1.1
  norm_num [fl] at hl
  by_contra! h
  nlinarith only [ha,hl,h]

theorem sign_hidden (h : E.Calibrated) (r : ℝ≥0) :
    (E.sign r).hidden ≤ (r:ℝ) * E.hidden := by
  have hb : Info.flip E.c 1 0 ≤ 1 := by
    apply (E.flip_mean 1 0).mono (Mean.const _ 1)
    intro p
    simpa [powerGap] using (Xr p).1
  have he : exp ((r:ℝ)*(Info.flip E.c 1 0 - 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos r.2 (sub_nonpos.mpr hb))
  let a := (r:ℝ)*(Info.flip E.c 1 0 - 1)
  let d := (r:ℝ)*E.hidden
  have hd : 0 ≤ d := mul_nonneg r.2 (E.hidden_nonneg h)
  have hg : a - d = (r:ℝ)*(Info.flip E.c 2 0 - 1) := by
    unfold a d
    rw [Experiment.flip_hidden h]
    ring
  rw [Experiment.flip_hidden (h.sign r),Experiment.sign_flip,Experiment.sign_flip,← hg,
    sub_eq_add_neg a d,Real.exp_add]
  have hw := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (Real.exp_pos a).le
  change exp a - exp a * exp (-d) ≤ d
  have hu : exp a * d ≤ d := mul_le_of_le_one_left hd he
  linarith only [hw,hu]

theorem warning_hidden (h : E.Calibrated) (hp : E.prior = P.data.ν) :
    E.warning.hidden ≤ E.hidden := by
  have he : E.b 1 ≤ 430/1000 := by
    rw [Experiment.b,hp]
    exact P.stable.1.2.le
  have hc : E.c 2 0 ≤ E.b 1 := (E.c_upper 1 0).trans_eq (h _)
  have hd := mul_le_of_le_one_right (E.hidden_nonneg h)
    (show E.b 1 + E.c 2 0 ≤ 1 by linarith only [hc,he])
  rw [Experiment.hidden,Experiment.warning_c,Experiment.warning,Experiment.power_b]
  unfold Experiment.hidden at *
  norm_num
  linarith only [hd]

theorem along_prior (hp : E.prior = P.data.ν) (ht : t ∈ Icc (0:ℝ) 1) :
    ((path E.warning ht).sign P.rate).prior = P.data.μ.map lack := by
  rw [Experiment.sign_prior,show (path E.warning ht).prior = E.warning.prior
    from prior_reveal _ ht,Experiment.warning_prior,hp,P.signs]

theorem along_hidden (h : E.Calibrated) (hp : E.prior = P.data.ν) (ht : t ∈ Icc (0:ℝ) 1) :
    ((path E.warning ht).sign P.rate).hidden ≤ 7 * E.hidden := by
  refine (sign_hidden (path_cal (h.power 1) ht) P.rate).trans ?_
  rw [path_hidden]
  have hw : 0 ≤ E.warning.hidden := E.warning.hidden_nonneg (h.power 1)
  exact mul_le_mul P.upper ((mul_le_of_le_one_left hw ht.2).trans (warning_hidden h hp))
    (mul_nonneg ht.1 hw) (by norm_num)

end ThreeSat.Thin
