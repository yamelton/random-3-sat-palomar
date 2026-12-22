module
public import MeasurePort
public import ThreeSat.Extremum.Compact
import all ThreeSat.Extremum.Compact
public import ThreeSat.Extremum.Score
import all ThreeSat.Extremum.Score
@[expose] public section


/-! Continuity of the functional and existence of a limiting experiment. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


open ThreeSat.Upper
variable {P : Process} {r : ℝ} {S : ℕ → Experiment}

theorem compact_prior {ν : Measure Msg} [IsProbabilityMeasure ν]
    (hi : Integrable (fun p => (1-p.val)⁻¹) ν)
    (u : Ultrafilter ℕ) (h : ∀ i, (S i).Calibrated)
    (hp : ∀ i, (S i).prior = ν) :
    ∃ E : Experiment, E.prior = ν ∧ E.Calibrated ∧
      ∀ n l, Tendsto (fun i => (S i).c n l) u (𝓝 (E.c n l)) := by
  let Q : ℕ → ProbabilityMeasure Weak.Square := fun i =>
    ⟨(S i).law.map embed,Measure.isProbabilityMeasure_map embed_m.aemeasurable⟩
  obtain ⟨μ,hm⟩ := limit_prob Q u
  let ω := (μ : Measure Weak.Square)
  haveI : IsProbabilityMeasure ω := μ.2
  haveI : IsProbabilityMeasure (ω.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure (ν.map Weak.closedMsg) :=
    Measure.isProbabilityMeasure_map closed_m.aemeasurable
  have hh : ω.map Prod.fst = ν.map Weak.closedMsg := by
    refine Weak.powers.ext fun i => ?_
    let f := Weak.powers.funs i
    have hc : Continuous f := Weak.powers.cont _
    rw [integral_map measurable_fst.aemeasurable hc.measurable.aestronglyMeasurable,
      integral_map closed_m.aemeasurable hc.measurable.aestronglyMeasurable]
    apply tendsto_nhds_unique (hm _ (hc.comp continuous_fst))
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    change (∫ p, (f ∘ Weak.closedMsg) p ∂ν) =
      ∫ p, (f ∘ Prod.fst) p ∂(S j).law.map embed
    rw [integral_map embed_m.aemeasurable (hc.comp continuous_fst).measurable.aestronglyMeasurable,
      ← hp j,Experiment.prior,integral_map measurable_fst.aemeasurable
        (hc.measurable.comp closed_m).aestronglyMeasurable]
    rfl
  haveI : IsProbabilityMeasure (ω.map restrict) :=
    Measure.isProbabilityMeasure_map restrict_m.aemeasurable
  let E : Experiment := {
    law := ω.map restrict
    finite := (mean_pull measurable_fst (lift_prior hh) (Mean.of_int hi)).integrable }
  have he : E.prior = ν := lift_prior hh
  have hl (n l : ℕ) : Tendsto (fun i => (S i).c n l) u (𝓝 (E.c n l)) := by
    change Tendsto _ _ (𝓝 (∫ p, Info.mixed n l p ∂ω.map restrict))
    rw [lift_mixed hh]
    refine (hm _ (Weak.mixed.cont (l,n))).congr' (Eventually.of_forall fun i => ?_)
    change (∫ p, Weak.mixed.funs (l,n) p ∂(S i).law.map embed) = _
    rw [integral_map embed_m.aemeasurable (Weak.mixed.cont _).measurable.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun p => mul_comm _ _
  refine ⟨E,he,?_,hl⟩
  intro l
  apply tendsto_nhds_unique (hl 1 l)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [h i,Experiment.b,Experiment.b,hp,he]

theorem compact (u : Ultrafilter ℕ) (h : ∀ i, (S i).Calibrated)
    (hp : ∀ i, (S i).prior = P.data.ν) :
    ∃ E : Experiment, E.prior = P.data.ν ∧ E.Calibrated ∧
      ∀ n l, Tendsto (fun i => (S i).c n l) u (𝓝 (E.c n l)) :=
  compact_prior P.data.finite u h hp

section
variable {ι : Type} {u : Filter ι} {f : ι → Array2} {a : Array2}
theorem flip_limit (h : ∀ n l, Tendsto (fun i => f i n l) u (𝓝 (a n l))) (n l : ℕ) :
    Tendsto (fun i => Info.flip (f i) n l) u (𝓝 (Info.flip a n l)) :=
  tendsto_finset_sum (range (n+1)) fun j _ => Tendsto.const_mul (signedChoose n j)
    (tendsto_finset_sum (range (l+1)) fun k _ => (h j k).const_mul (signedChoose l k))
theorem iterate_limit (h : ∀ n l, Tendsto (fun i => f i n l) u (𝓝 (a n l)))
    (rate : ℝ) (n l : ℕ) :
    Tendsto (fun i => iterateMoments rate (f i) n l) u (𝓝 (iterateMoments rate a n l)) := by
  apply flip_limit
  intro j k
  exact ((Tendsto.const_mul rate ((flip_limit (f := fun i n l => f i n l^2)
    (a := fun n l => a n l^2) (fun n l => (h n l).pow 2) j k).sub_const 1))).rexp

theorem score_limit {Q : ι → Experiment} {E : Experiment}
    (h : ∀ n l, Tendsto (fun i => (Q i).c n l) u (𝓝 (E.c n l))) (P : Process) (m : Index) :
    Tendsto (fun i => score P (Q i) m) u (𝓝 (score P E m)) := by
  simp only [score,Experiment.bill,Experiment.deficit,Experiment.field_c,← Experiment.c_zero,price]
  have hi := iterate_limit (f := fun i => (Q i).c) h (P.rate:ℝ)
  exact ((((hi _ _).sub (hi _ _)).pow 2).const_mul _).sub (Tendsto.const_mul _ (Tendsto.const_mul _
    (((((h _ _).sub (h _ _)).pow 2).mul ((h _ _).add ((h _ _).const_mul _))).div_const _)))

end

theorem continuous {u : Filter ℕ} {E : Experiment} (h : ∀ i, (S i).Calibrated)
    (hp : ∀ i, (S i).prior = P.data.ν) (hh : E.Calibrated) (he : E.prior = P.data.ν)
    (hr : (P.rate:ℝ) = 3*r/2)
    (hc : ∀ n l, Tendsto (fun i => (S i).c n l) u (𝓝 (E.c n l))) :
    Tendsto (fun i => (S i).difference P.rate r) u (𝓝 (E.difference P.rate r)) := by
  have hu := (major_sum (E.field P.rate)).add ((major_sum E).mul_left (2*(P.rate:ℝ)))
  have ht := tendsto_tsum_of_dominated_convergence hu
    (score_limit (Q := S) hc P) (Eventually.of_forall fun i m => by
      have hb := score_bound (h i) P m
      rw [major_eq ((hp i).trans he.symm),major_eq ((Experiment.field_prior (hp i)).trans
        (Experiment.field_prior he).symm)] at hb
      exact (Real.norm_eq_abs _).trans_le hb)
  rw [(score_sum hh he hr).tsum_eq] at ht
  exact ht.congr' (Eventually.of_forall fun i => (score_sum (h i) (hp i) hr).tsum_eq)

end ThreeSat.Extremum
