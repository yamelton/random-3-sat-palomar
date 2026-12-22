module
public import TrackSharpValue.Spec
import all TrackSharpValue.Spec
public import ThreeSat.Analytic.Major
import all ThreeSat.Analytic.Major
@[expose] public section


/-! A common rear ceiling bounds both exponentials. Combining the
coarse level bound, mode-one estimate and the additional bound by
the exponential chord permits a pointwise minimum in the front factor. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace TrackSharpValue
open ThreeSat ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal
open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Mesh
open ThreeSat.Tint hiding Chart
open ThreeSat.Blind
set_option maxHeartbeats 420000
set_option maxRecDepth 8192


variable {E D : Experiment} {r : ℝ≥0} {pol : Bool} {δ : ℝ}
    {V : ℕ → ℝ} {A B : Chart} {n s : ℕ}

theorem Roof.exp_le (hv : Roof E r V) (hd : D.Calibrated) (hp : D.prior = E.prior)
    (p q : Beam) (hq : q.key.1 ≤ 40) :
    Real.exp (level D.warning r (colS p) (colT q)) ≤ V (q.key.1 + offset p) := by
  refine (Real.exp_le_exp.mpr ?_).trans (hv _ (by unfold offset; split <;> omega))
  have he (x : ℝ) : Analytic.ceiling E.warning r x = Analytic.ceiling D.warning r x := by
    simp only [Analytic.ceiling,priorPower,Experiment.warning_prior,hp]
  rw [he]
  unfold offset
  split
  · have hh : (colT q).val.re+1/2 = ((q.key.1+0:ℕ):ℝ)/2 := by
      change ((q.key.1:ℝ)-1)/2+1/2=_
      push_cast; ring
    exact (level_cap (hd.power 1) _ _ _).trans_eq (congrArg (Analytic.ceiling D.warning r) hh)
  next h =>
    have hh : (colT q).val.re+1 = ((q.key.1+1:ℕ):ℝ)/2 := by
      change ((q.key.1:ℝ)-1)/2+1=_
      push_cast; ring
    have hu : 1 ≤ (colS p).val.re := by
      change 1 ≤ ((p.key.1:ℝ)+1)/2
      have ha : (1:ℝ) ≤ p.key.1 := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith only [ha]
    exact (level_cap_one (hd.power 1) _ hu _).trans_eq (congrArg (Analytic.ceiling D.warning r) hh)

theorem basic_bound (hc : E.Calibrated) (hd : D.Calibrated) (hp : E.prior = D.prior)
    (hs : Safe E.warning r) (p q : Beam) {v : ℝ}
    (hx : exp (level E.warning r (colS p) (colT q)) ≤ v)
    (hy : exp (level D.warning r (colS p) (colT q)) ≤ v) :
    Mellin.gap (level E.warning r (colS p) (colT q))
      (level D.warning r (colS p) (colT q)) ≤ basic p * v := by
  have hb := coarse_bound (rough_diff (hc.power 1) (hd.power 1) hs.rate _ _) hx hy
  unfold basic
  split
  next h =>
    rw [min_mul_of_nonneg _ _ ((exp_pos _).le.trans hx)]
    refine le_min hb (fine_bound ?_ hx hy)
    have hw : E.warning.prior = D.warning.prior := by
      rw [Experiment.warning_prior,Experiment.warning_prior,hp]
    unfold colS Mesh.rowS
    rw [h]
    exact central_diff (Match.of_prior (hc.power 1) (hd.power 1) hw hs) _ _
  · exact hb

theorem chord_bound {x y v c : ℝ} (hd : |x-y| ≤ c)
    (hx : exp x ≤ v) (hy : exp y ≤ v) :
    Mellin.gap x y ≤ c^2/2*v := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  refine (Polarized.chord x y).trans ?_
  exact mul_le_mul (by linarith only [he]) (by linarith only [hx,hy]) (by positivity)
    (by positivity)

def Distance (E : Experiment) (pol : Bool) (r : ℝ≥0) (δ : ℝ) : Prop :=
  ∀ (p q : Beam), |level E.warning r (colS p) (colT q) -
    level (anchor E pol).warning r (colS p) (colT q)| ≤
      if pol then small δ p else slope δ p * Curvature.coeff (colS p)

theorem pointwise_of_distance (h : E.Calibrated) (hs : Safe E.warning r) (hv : Roof E r V)
    (hb : ∀ j < s, (beam B j).key.1 ≤ 40) (hd : Distance E pol r δ) :
    Pointwise A B n s E pol r δ V := by
  intro i _ j hj
  let p := beam A i
  let q := beam B j
  have hc := anchor_cal h pol
  have hp := anchor_prior E pol
  have hx := hv.exp_le h rfl p q (hb j hj)
  have hy := hv.exp_le hc hp p q (hb j hj)
  have ha := basic_bound h hc hp.symm hs p q hx hy
  have ht := chord_bound (hd p q) hx hy
  have he : Mellin.gap (level E.warning r (colS p) (colT q))
      (level (anchor E pol).warning r (colS p) (colT q)) ≤
      front pol δ p * V (q.key.1 + offset p) := by
    have hv' := (exp_pos _).le.trans hx
    unfold front
    split
    next ht' =>
      rw [min_mul_of_nonneg _ _ hv']
      rw [if_pos ht'] at ht
      exact le_min ha ht
    next ht' =>
      rw [min_mul_of_nonneg _ _ hv']
      rw [if_neg ht',mul_pow] at ht
      exact le_min ha ht
  change (eta p*eta q)^2 * _ ≤ eta p^2 * front pol δ p *
    (eta q^2 * V (q.key.1 + offset p))
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg (eta p*eta q))).trans_eq
  ring

#print axioms pointwise_of_distance
end TrackSharpValue
