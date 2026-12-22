module
public import ThreeSat.Extremum.Stationary
import all ThreeSat.Extremum.Stationary
public import ThreeSat.Extremum.Limit
import all ThreeSat.Extremum.Limit
public import ThreeSat.Thin.Polar
import all ThreeSat.Thin.Polar
@[expose] public section


/-! Any violation is witnessed at a stationary experiment. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


variable {E : Experiment} {P : Process} {r : ℝ}

theorem attain (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : (P.rate:ℝ) = 3*r/2) :
    ∃ D : Experiment, D.prior = P.data.ν ∧ D.Calibrated ∧ Maximum P r D := by
  let S : Set ℝ := {x | ∃ D : Experiment,
    D.prior = P.data.ν ∧ D.Calibrated ∧ D.difference P.rate r = x}
  have he : S.Nonempty := ⟨_,E,hp,h,rfl⟩
  have hb : BddAbove S := by
    refine ⟨∑' m, (major (E.field P.rate) m + 2*(P.rate:ℝ)*major E m),?_⟩
    rintro _ ⟨D,hd,d,rfl⟩
    refine hasSum_le (fun m => ?_) (score_sum d hd hr)
      ((major_sum (E.field P.rate)).add ((major_sum E).mul_left _)).hasSum
    have hu := score_bound d P m
    rw [major_eq (hd.trans hp.symm),major_eq ((Experiment.field_prior hd).trans
      (Experiment.field_prior hp).symm)] at hu
    exact (le_abs_self _).trans hu
  obtain ⟨u,_,hu,hs⟩ := exists_seq_tendsto_sSup he hb
  change ∀ n : ℕ, ∃ D : Experiment, D.prior = P.data.ν ∧ D.Calibrated ∧
    D.difference P.rate r = u n at hs
  choose D hd d ht using hs
  obtain ⟨A,ha,a,hc⟩ := compact (Ultrafilter.of atTop) d hd
  refine ⟨A,ha,a,?_⟩
  intro B hB b
  have heq : A.difference P.rate r = sSup S := tendsto_nhds_unique
    (continuous d hd a ha hr hc) ((hu.mono_left (Ultrafilter.of_le _)).congr'
      (Eventually.of_forall fun i => (ht i).symm))
  rw [heq]
  exact le_csSup hb ⟨B,hB,b,rfl⟩

def FixedComparison (P : Process) (r : ℝ) : Prop :=
  ∀ (E : Experiment) (hp : E.prior = P.data.ν) (h : E.Calibrated),
    (next h hp).c = E.c → 1/10^8 < E.hidden → 0 < E.explained →
      E.difference P.rate r ≤ 0

theorem sufficient [P.data.Bounds] (hr : (P.rate:ℝ) = 3*r/2) (hpos : 0 < (P.rate:ℝ))
    (hu : 2*(P.rate:ℝ) ≤ β) (hb : Balanced P r) (hc : FixedComparison P r) :
    MomentComparison P r := by
  intro E hp h
  obtain ⟨D,hd,d,hm⟩ := attain h hp hr
  rw [← Experiment.difference_eq]
  refine (hm E hp h).trans ?_
  rcases le_or_gt D.hidden (1/10^8) with he|he
  · exact (polar d hd hu hr he).trans
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (cost_nn D)) (by norm_num))
  rcases (D.explained_nonneg d).eq_or_lt with hz|hz
  · rw [← Experiment.cancellation hb hd]
    exact (Experiment.Blind.equality (show D.Blind from hz.symm) d _ _).le
  exact hc D hd d (stationary d hd hr hpos hm) he hz

end ThreeSat.Extremum
