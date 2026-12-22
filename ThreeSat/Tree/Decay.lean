module
public import ThreeSat.Tree.Terms
import all ThreeSat.Tree.Terms
@[expose] public section


/-!
Geometric loss of free supports, including conditional on no warning
on the root edge. The latter estimate uses the certified inverse moment.
-/

open MeasureTheory Set Filter Topology ThreeSat.Stability
noncomputable section

namespace ThreeSat.Tree

def stay (x : Child) := prob x / (1 - value x)

@[fun_prop] theorem stay_meas : Measurable stay := by unfold stay; fun_prop

theorem stay_range (x : Child) : stay x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (prob_nonneg x) (sub_nonneg.mpr (value_range x).2.le),
    (div_le_one (sub_pos.mpr (value_range x).2)).mpr (prob_le x)⟩

theorem stay_young (x : Child) (t : ℝ) :
    (2*t)*stay x ≤ prob x + t^2*(1-value x)⁻¹ := by
  have hp := sub_pos.mpr (value_range x).2
  rw [stay,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  nlinarith only [sq_nonneg (t-prob x),mul_le_mul_of_nonneg_left (prob_le x) (prob_nonneg x)]

def retention (P : Process) := (7 + P.ctrl.speed)/8

theorem retention_pos (P : Process) : 0 < retention P := by
  have hh := P.ctrl.speed_pos
  unfold retention
  positivity

theorem retention_lt (P : Process) : retention P < 1 := by
  unfold retention
  linarith only [P.ctrl.maxSpeed]

namespace Branch
variable {P : Process} (L : Branch P)

def S := ∫ x, stay x ∂L.law
theorem S_range : L.S ∈ Icc (0:ℝ) 1 := mean_range stay_meas stay_range

theorem S_sq : L.S^2 ≤ 14/3 * L.D := by
  have hs : Mean L.law stay L.S := Mean.of_int (bounded' stay_meas stay_range)
  have he := mean_pull childX_meas L.survey (Mean.of_int P.data.finite)
  let t := 3/14 * L.S
  have hb := (hs.scale (2*t)).mono (L.D_mean.add (he.scale (t^2))) (fun x => stay_young x t)
  have hc := mul_le_mul_of_nonneg_left P.data.inv (sq_nonneg t)
  dsimp only [t] at hb hc
  linarith only [hb,hc]

theorem contraction : L.step.G ≤ retention P * L.G := by
  have hb : (P.rate:ℝ)*P.meanX*L.D ≤ 7 := by
    have hu : P.meanX ≤ 1 := P.meanX_bounds.2.trans (by norm_num)
    have hm : 0 ≤ P.meanX := le_trans (by norm_num) P.meanX_bounds.1
    exact (mul_le_of_le_one_right (mul_nonneg P.rate.2 hm) L.D_range.2).trans
      ((mul_le_of_le_one_right P.rate.2 hu).trans P.upper)
  have hm : 0 ≤ P.meanX := le_trans (by norm_num) P.meanX_bounds.1
  have hz : (0:ℝ) ≤ P.rate := P.rate.2
  have ha := mul_nonneg (mul_nonneg hz hm) L.D_range.1
  have hs := mul_nonneg hz (sq_nonneg L.D)
  have hc : P.ctrl.speed + P.rate*P.meanX*L.D ≤ (1+P.rate*(2*P.meanX*L.D + L.D^2)/2)*(retention P) := by
    have hz' := mul_nonneg (retention_pos P).le hs
    have hu := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr P.ctrl.maxSpeed.le)
    unfold retention at hz' ⊢
    linarith only [hu,hz']
  have hp : (0:ℝ) < 1+P.rate*(2*P.meanX*L.D + L.D^2)/2 := by linarith only [ha,hs]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc _ (retention P)]
  exact L.upper.trans (mul_le_mul_of_nonneg_right hc L.G_range.1)

end Branch

variable (P : Process)

theorem weighted_depth (n : ℕ) : (layer P n).G ≤ (retention P)^n * 2 := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using (layer P 0).G_range.2
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (layer P n).contraction.trans (mul_le_mul_of_nonneg_left ih (retention_pos P).le)

theorem support_depth (n : ℕ) : (layer P n).D ≤ (retention P)^n * 2 :=
  (layer P n).D_le_G.trans (weighted_depth P n)

theorem conditional_depth (n : ℕ) : (layer P n).S^2 ≤ 14/3 * ((retention P)^n * 2) :=
  (layer P n).S_sq.trans (mul_le_mul_of_nonneg_left (support_depth P n) (by norm_num))

theorem support_vanish : Tendsto (fun n => (layer P n).D) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (layer P n).D_range.1) (support_depth P) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (retention_pos P).le (retention_lt P)).mul_const 2

theorem conditional_vanish : Tendsto (fun n => (layer P n).S) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (layer P n).S_range.1)
    (fun n => Real.le_sqrt_of_sq_le ((layer P n).S_sq)) ?_
  simpa using ((support_vanish P).const_mul (14/3)).sqrt

end ThreeSat.Tree
