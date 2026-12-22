module
public import SPAnalysis.MixedGramIntegral
import all SPAnalysis.MixedGramIntegral
public import SPAnalysis.GramHalfline
import all SPAnalysis.GramHalfline
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.Global
set_option maxRecDepth 8000

def summedCorrection {a : ℕ} (v : Fin a → ℝ) (n : ℕ) (m : ModeTerm) :=
  ∑ j ∈ Finset.range m.cells.size,max 0 m.cells[j]!.bound.lower*
    (∑ i,v i*(physicalValues n 0 0).average j i.val)^2

theorem weighted_features {a : ℕ} (v : Fin a → ℝ) (n : ℕ) {t : ℝ} (pos : 0<t) :
    gramWeight n t*(∑ i,v i*gramFeature n (i.val+1) t)^2 = harmonicMass v n t := by
  by_cases zero : n=0
  · subst n; simp only [harmonicMass,gramWeight,gramFeature,if_true,←mul_div_assoc,←Finset.sum_div]
    field_simp [pos.ne']
  · simp [harmonicMass,gramWeight,gramFeature,zero]

theorem mode_correction {k T d a : ℕ} {b : MomentBounds} {tables : Array ModeTables}
    {sigma tau dr wr : I} {result : GramResult} (tr : GramTrace k b tables sigma tau dr wr result)
    (built : fourierTables T d=some tables) (hk : 0<k-1) (x y : SurveyPropagation.Law)
    (hx : MomentInput k b x) (hy : MomentInput k b y) (s : Icc (0:ℝ) 1) (n : ℕ) (small : n<8)
    (ρ : ℝ≥0) {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) (hs : sigma.Contains σ) (ht : tau.Contains τ)
    (hr : (scale dr k).Contains (2*(ρ:ℝ))) (v : Fin a → ℝ) :
    let w := mixedWarnings (productLaw (k-1) hk x) (productLaw (k-1) hk y) s
    resolvedGram v ρ w σ τ n + summedCorrection v n tr.modes[n]! ≤ tr.zeroBounds[n]!.upper*fullGram v n := by
  let w := mixedWarnings (productLaw (k-1) hk x) (productLaw (k-1) hk y) s
  let sn := tr.zeroBounds[n]!.upper
  let m := tr.modes[n]!
  let F (t : ℝ) := (sn-resolventAt ρ w σ τ n t)*harmonicMass v n t
  let grid (j : ℕ) := (j:ℝ)/mesh
  have Gint := harmonic_mass_int v n
  have Rint := resolved_mass_int v ρ w t0 st n
  have fi : Integrable F := ((Gint.const_mul sn).sub Rint).congr (ae_of_all _ fun t => by dsimp [F]; ring)
  have n9 : n<9 := by omega
  have fn (t : ℝ) : 0≤F t := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (harmonic_mass_nonneg ..)
    exact resolvent_mixed_upper ρ _ _ s n t t0 st
      (stored_mode_bound tr built hk x hx n n n9 le_rfl t ρ t0 st hs ht hr)
      (stored_mode_bound tr built hk y hy n n n9 le_rfl t ρ t0 st hs ht hr)
  obtain ⟨_,_,table⟩ := fourier_tables_facts _ _ _ built
  have av := ((accepted_mode_table n T d _ (table n n9)).regular (by omega)).2.1
  have size : m.cells.size=mesh*T := (mode_term_data ((tabulate_success _ _ _ tr.modeTable).2 n small)).2.2.1.trans (by simp [av,modeAverages])
  have each (j : ℕ) (hj : j< m.cells.size) :
      max 0 m.cells[j]!.bound.lower*(∑ i,v i*(physicalValues n 0 0).average j i.val)^2 ≤ ∫ t in grid j..grid (j+1),F t := by
    refine (mixed_gram_cell tr built hk x y hx hy s n j small (size ▸ hj) ρ t0 st hs ht hr v).trans_eq ?_
    apply intervalIntegral.integral_congr_ae
    exact ae_of_all _ fun t inside => by
      have up : grid j≤grid (j+1) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (Nat.cast_nonneg _)
      have h0 : 0≤grid j := by dsimp [grid]; positivity
      change t ∈ uIoc (grid j) (grid (j+1)) at inside
      rw [uIoc_of_le up] at inside
      rw [mul_assoc,weighted_features v n (h0.trans_lt inside.1)]
      rfl
  have sum := Finset.sum_le_sum (fun j (hj : j∈Finset.range m.cells.size) => each j (Finset.mem_range.mp hj))
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=grid) (fun j _ => fi.intervalIntegrable)] at sum
  have z : grid 0=0 := by simp [grid]
  have tpos : 0≤grid m.cells.size := by dsimp [grid]; positivity
  rw [z,intervalIntegral.integral_of_le tpos] at sum
  have gt := setIntegral_mono_set (μ:=volume) (t:=Ioi (0:ℝ)) fi.integrableOn (ae_of_all _ fn)
    (show Ioc 0 (grid m.cells.size) ⊆ Ioi 0 from fun _ h => h.1).eventuallyLE
  have h := sum.trans gt
  have eqn : (∫ t in Ioi (0:ℝ),F t)=sn*fullGram v n-resolvedGram v ρ w σ τ n := by
    simp_rw [F,sub_mul]
    rw [integral_sub (Gint.integrableOn.const_mul sn) Rint.integrableOn,integral_const_mul]; rfl
  rw [eqn] at h
  change resolvedGram v ρ w σ τ n + summedCorrection v n m ≤ sn*fullGram v n
  change summedCorrection v n m ≤ _ at h; linarith only [h]

end SPA.Global
