module
public import ThreeSat.Blind.Average
import all ThreeSat.Blind.Average
@[expose] public section


/-! The average sign law on a segment. Multiplying its power moments by
the increment of the input recovers the increment of the output. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


variable {E D Ω : Experiment} {r : ℝ≥0}

def exponent (E : Experiment) (r : ℝ≥0) (i j : ℕ) :=
  (r:ℝ)*(Info.flip E.c i j-1)

def samples (E D : Experiment) (r : ℝ≥0) (n k : ℕ) :=
  (blend E D (mesh_ok n k)).sign r

def many (E D : Experiment) (r : ℝ≥0) (n : ℕ) :=
  avg (samples E D r n) n

theorem flip_at (E D : Experiment) (r : ℝ≥0) (n k i j : ℕ) :
    Info.flip (samples E D r n k).c i j =
      exp ((1-mesh n k)*exponent E r i j+mesh n k*exponent D r i j) := by
  rw [samples,Experiment.sign_flip,blend_c,flip_line]
  unfold exponent
  congr 1
  ring

theorem many_step (E D : Experiment) (r : ℝ≥0) (n i j : ℕ) :
    (exp ((exponent D r i j-exponent E r i j)/((n:ℝ)+1))-1)*((n:ℝ)+1)*
      Info.flip (many E D r n).c i j =
    Info.flip (D.sign r).c i j - Info.flip (E.sign r).c i j := by
  rw [many,mul_assoc,avg_flip]
  simp_rw [flip_at,Experiment.sign_flip]
  exact exponential_sum n _ _

theorem many_max (E D : Experiment) (r : ℝ≥0) (n i j : ℕ) :
    Info.flip (many E D r n).c i j ≤
      max (Info.flip (D.sign r).c i j) (Info.flip (E.sign r).c i j) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  rw [many,avg_flip,Experiment.sign_flip,Experiment.sign_flip]
  refine le_trans (sum_le_sum (g := fun _ => max (exp (exponent D r i j)) (exp (exponent E r i j)))
    fun k _ => ?_) (by simp [exponent])
  rw [flip_at]
  have hw := (mesh_ok n k)
  rcases le_total (exponent D r i j) (exponent E r i j) with he|he
  · exact le_max_of_le_right (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left he hw.1]))
  exact le_max_of_le_left (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hw.2)]))

structure Trace (E D Ω : Experiment) (r : ℝ≥0) : Prop where
  prior : Ω.prior = (E.sign r).prior
  cal : Ω.Calibrated
  explained : Ω.explained ≤ max (D.sign r).explained (E.sign r).explained
  diff : ∀ i j,
    Info.flip (D.sign r).c i j - Info.flip (E.sign r).c i j =
      (r:ℝ)*Info.flip Ω.c i j * (Info.flip D.c i j - Info.flip E.c i j)

theorem flip_zero_eq (hp : E.prior = D.prior) (j : ℕ) :
    Info.flip E.c 0 j = Info.flip D.c 0 j := by
  simp [Info.flip,Upper.row,Experiment.c_zero,Experiment.b,hp]

theorem sign_eq (hp : E.prior = D.prior) (r : ℝ≥0) :
    (E.sign r).prior = (D.sign r).prior := by rw [Experiment.sign_prior,Experiment.sign_prior,hp]

theorem trace_exists (he : E.Calibrated) (hd : D.Calibrated) (hp : E.prior = D.prior)
    (r : ℝ≥0) : ∃ Ω, Trace E D Ω r := by
  have hh (n k : ℕ) : (samples E D r n k).prior = (E.sign r).prior :=
    sign_eq (blend_prior hp _) _
  have hx (n k : ℕ) : (samples E D r n k).Calibrated :=
    (blend_cal he hd hp _).sign _
  have hi : Integrable (fun x => (1-x.val)⁻¹) (E.sign r).prior :=
    (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      measurable_fst.aemeasurable).mpr (E.sign r).finite
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨Ω,hΩ,ho,ht⟩ := compact_prior (S := many E D r) hi u
    (fun n => avg_cal (hh n) (hx n) n) (fun n => avg_prior (hh n) n)
  have hc := flip_limit (f := fun n => (many E D r n).c) ht
  refine ⟨Ω,hΩ,ho,?_,?_⟩
  · rw [Experiment.flip_explained ho,Experiment.flip_explained (hd.sign _),
      Experiment.flip_explained (he.sign _),flip_zero_eq hΩ,
      flip_zero_eq (sign_eq hp.symm r),max_sub_sub_right,sub_le_sub_iff_right]
    exact le_of_tendsto' (hc 2 0) fun n => many_max _ _ _ _ _ _
  · intro i j
    have hu := ((exponential_limit (exponent D r i j - exponent E r i j)).mono_left
      (Ultrafilter.of_le atTop)).mul (hc i j)
    have hw := tendsto_nhds_unique
      (hu.congr' (Eventually.of_forall fun n => many_step E D r n i j)) tendsto_const_nhds
    rw [← hw]
    unfold exponent
    ring

end ThreeSat.Blind
