module
public import SPAnalysis.ProbeLimit
import all SPAnalysis.ProbeLimit
@[expose] public section


noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace SurveyPropagation.Fourier

/-- Coefficients of any two convergent positive-order expansions on [0,1)
agree, even when the coefficients have no uniform bound on the unit circle. -/
theorem warning_series_unique {A B : ℕ → ℝ} {F : Message → ℝ}
    (ha : ∀ p : Message, HasSum (fun j => A j*(p:ℝ)^(j+1)) (F p))
    (hb : ∀ p : Message, HasSum (fun j => B j*(p:ℝ)^(j+1)) (F p)) (r : ℕ) :
    A r = B r := by
  let h : Message := ⟨1/2,by norm_num,by norm_num⟩
  let shrink (p : Message) : Message := ⟨(h:ℝ)*(p:ℝ),mul_nonneg h.2.1 p.2.1,
    (mul_le_of_le_one_left p.2.1 h.2.2.le).trans_lt p.2.2⟩
  let scaled (C : ℕ → ℝ) (j : ℕ) := C j*(h:ℝ)^(j+1)
  have lim {C : ℕ → ℝ} (hc : ∀ p : Message, HasSum (fun j => C j*(p:ℝ)^(j+1)) (F p)) :
      Tendsto (fun n => probeValue r (radius n) (fun p => F (shrink p))) atTop (𝓝 (scaled C r)) := by
    have absSum := (hc h).summable.abs
    apply sample_limit r (M := ∑' j, |scaled C j|)
    · intro j; exact absSum.le_tsum j (fun i _ => abs_nonneg _)
    · intro p
      refine (hc (shrink p)).congr_fun (fun j => ?_)
      dsimp only [scaled,shrink]
      rw [mul_pow]; ring
  have eqn := tendsto_nhds_unique (lim ha) (lim hb)
  exact mul_right_cancel₀ (pow_ne_zero _ (show (h:ℝ)≠0 by dsimp [h]; norm_num)) eqn

end SurveyPropagation.Fourier
