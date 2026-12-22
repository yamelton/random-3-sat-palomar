module
public import ThreeSat.Gain.Extract
import all ThreeSat.Gain.Extract
public import ThreeSat.Limits.Subsequence
import all ThreeSat.Limits.Subsequence
@[expose] public section


/-! No observation space survives the passage to the limit. A
counterexample would yield one calibrated scalar refinement. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Gain

open ThreeSat.Info

open ThreeSat.Path

open Tree Stability Binary.Construction

variable {S : ℕ → Scheme} {r B τ : ℝ} {T : Process} {P : ℕ → Law Reading} {E : Experiment}

theorem convergence (hs : Standard S T)
    (hb : ∀ n, Bounded (S n) B) (hd : Tendsto (fun n => (S n).ratio) atTop (𝓝 r))
    (hf : ∀ n, Binary.fair (P n)) (hp : ∀ n, budget (empirical (P n)) ≤ 5)
    (he : Converges (fun n => empirical (P n)) E) :
    Tendsto (fun n => Binary.functional (S n).toFrame (P n)) atTop (𝓝 (E.value T.rate r)) := by
  have hc : Converges (fun n => trial (S n).toFrame false (P n)) E.clause := by
    intro i j
    simp only [clause,Experiment.clause_c]
    exact (he i j).pow 3
  have hx := hc.gain (fun n => clause_calibrated _ _ (hf n))
    (fun n => budget_bound _ (hb n) _ (hp n))
  have hy := (site_limit hs.sites he).gain
    (fun n => site_calibrated _ _ (square_calibrated _ _ (hf n)))
    (fun n => budget_bound _ (hb n) _ ((square_budget _ _).trans (hp n)))
  simp only [Binary.functional,score_eq,Experiment.value]
  exact hy.sub ((hd.const_mul 2).mul hx)

theorem scalar (h : Family S r B τ) (hs : Standard S T)
    (hz : Balanced T r) (hc : Comparison T r) : Binary.ScalarBound S := by
  intro a ha
  by_contra ht
  obtain ⟨m,hm,hu⟩ := extraction_of_frequently_atTop (not_eventually.mp ht)
  push Not at hu
  choose Q hq hf hw using hu
  have hp (i : ℕ) :
      Tendsto (fun n => (empirical (Q n)).b i) atTop (𝓝 (moment T.data.ν i)) := by
    refine ((hs.estimate h i).comp hm.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,b_empirical]
    exact congrArg (fun p => Law.E p (fun x : Rate => x.val^i)) (hq n).symm
  obtain ⟨l,E,hl,he,hE⟩ := extract hp
  have hb (n : ℕ) : budget (empirical (Q n)) ≤ 5 := by
    rw [budget_empirical,hq]
    exact (believed_cap _ _ _).trans ((h.bounded _).cap _)
  have hc' := convergence (hs.subsequence (hm.comp hl))
    (fun n => h.bounded _) (h.density.comp (hm.comp hl).tendsto_atTop)
    (fun n => hf (l n)) (fun n => hb (l n)) hE
  have hh : a ≤ E.value T.rate r := ge_of_tendsto' hc' (fun n => (hw (l n)).le)
  rw [Experiment.cancellation hz he,Experiment.difference] at hh
  exact ha.not_ge (hh.trans (sub_nonpos.mpr
    (hc E he (hE.calibration (fun n => calibrated _ (hf _))))))

end ThreeSat.Gain
