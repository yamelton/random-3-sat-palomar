module
public import SPAnalysis.GlobalCellSums
import all SPAnalysis.GlobalCellSums
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.Global
set_option maxRecDepth 8000

def gramComparison {a : ℕ} (v : Fin a → ℝ) (zs : ThreeBox.Box) (modes : Array ModeTerm) : ℝ :=
  zs[8]!.upper*diagonalGram v + ∑ n ∈ Finset.range modes.size,
    ((zs[n]!.upper-zs[8]!.upper)*fullGram v n - summedCorrection v n modes[n]!)

/-- The normalized Gram form integrated over every frequency and all modes
is bounded by the checked finite comparison on the physical features. -/
theorem comparison_upper {k T d a : ℕ} {b : MomentBounds} {tables : Array ModeTables}
    {sigma tau dr wr : I} {result : GramResult} (tr : GramTrace k b tables sigma tau dr wr result)
    (built : fourierTables T d=some tables) (hk : 0<k-1) (x y : SurveyPropagation.Law)
    (hx : MomentInput k b x) (hy : MomentInput k b y) (s : Icc (0:ℝ) 1)
    (ρ : ℝ≥0) {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) (hs : sigma.Contains σ) (ht : tau.Contains τ)
    (hr : (scale dr k).Contains (2*(ρ:ℝ))) (v : Fin a → ℝ) :
    let w := mixedWarnings (productLaw (k-1) hk x) (productLaw (k-1) hk y) s
    ‖resolved ρ w t0 st (coordSum v)‖^2/2 ≤ gramComparison v tr.zeroBounds tr.modes := by
  let w := mixedWarnings (productLaw (k-1) hk x) (productLaw (k-1) hk y) s
  let base := tr.zeroBounds[8]!.upper
  let diff (n : ℕ) := (tr.zeroBounds[n]!.upper-base)*fullGram v n - summedCorrection v n tr.modes[n]!
  let finite (n : ℕ) := if n<tr.modes.size then diff n else 0
  have fin : HasSum finite (∑ n ∈ Finset.range tr.modes.size, diff n) := by
    have h : HasSum finite (∑ n ∈ Finset.range tr.modes.size,finite n) :=
      hasSum_sum_of_ne_finset_zero fun n nmem => if_neg (show ¬n<tr.modes.size by simpa using nmem)
    convert h using 1; exact Finset.sum_congr rfl (fun n hn => (if_pos (Finset.mem_range.mp hn)).symm)
  have all := ((gram_diagonal_identity v).mul_left base).add fin
  have count := (tabulate_success _ _ _ tr.modeTable).1
  apply hasSum_le _ (resolved_halfline v ρ w t0 st) all
  intro n; change resolvedGram v ρ w σ τ n ≤ base*fullGram v n+finite n
  by_cases hn : n<tr.modes.size
  · have small : n<8 := count ▸ hn
    have bound := mode_correction tr built hk x y hx hy s n small ρ t0 st hs ht hr v
    change resolvedGram v ρ w σ τ n+summedCorrection v n tr.modes[n]! ≤ tr.zeroBounds[n]!.upper*fullGram v n at bound
    simp only [finite,if_pos hn,diff]; linarith only [bound]
  · simp only [finite,if_neg hn,add_zero]
    have high : 8≤n := by omega
    have sup (t : ℝ) : resolventAt ρ w σ τ n t≤base := resolvent_mixed_upper ρ _ _ s n t t0 st
      (stored_mode_bound tr built hk x hx 8 n (by decide) high t ρ t0 st hs ht hr)
      (stored_mode_bound tr built hk y hy 8 n (by decide) high t ρ t0 st hs ht hr)
    rw [resolvedGram,fullGram,←integral_const_mul]
    exact integral_mono (resolved_mass_int v ρ w t0 st n).integrableOn ((harmonic_mass_int v n).integrableOn.const_mul base)
      (fun t => mul_le_mul_of_nonneg_right (sup t) (harmonic_mass_nonneg ..))

end SPA.Global
