module
public import EndpointAudit.SiteQuadrature
import all EndpointAudit.SiteQuadrature
public import SPAnalysis.EndpointWeights
import all SPAnalysis.EndpointWeights
public import SPAnalysis.PrintedDamping
import all SPAnalysis.PrintedDamping
public import SPAnalysis.FiniteSiteGrid
import all SPAnalysis.FiniteSiteGrid
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.SiteQuadrature
set_option maxRecDepth 8000

theorem packed_sum (N : ℕ) (box : ℕ → I) (value : ℕ → ℝ)
    (h : ∀ j<N,(box j).Contains (value j)) : (sum N box).Contains (∑ j ∈ Finset.range N,value j) := by
  let P (n : ℕ) (s : I) := s.Contains (∑ j ∈ Finset.range n,value j)
  apply bounded_range N P _ zero
  · simpa [P,zero] using I.contains_whole 0
  · intro j hj a ha
    simpa only [P,Finset.sum_range_succ] using I.contains_add ha (h j hj)

private theorem same_masses (ms : Array Mark) (n : ℕ) : masses ms n=modeMass ms n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [masses,modeMass,ih]

theorem same_columns (ms : Array Mark) (n : ℕ) : columns ms n=markColumns ms n := by
  unfold columns
  rw [same_masses]; rfl

theorem weight_contains (n j : ℕ) (hj : j≤1024) (active : 0<n ∨ 0<j) :
    (weight n j).Contains (density n ((j:ℝ)/16)) := by
  have start := zero_frequency_start constants_valid.2.1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      have pos : 0<j := by omega
      simpa only [weight,if_neg pos.ne'] using (printed_base_densities j pos hj).1
    | 1 =>
      by_cases z : j=0
      · subst j; simpa [weight] using start.2
      · simpa only [weight,if_neg z] using (printed_base_densities j (by omega) hj).2
    | n+2 =>
      by_cases both : n=0 ∧ j=0
      · obtain ⟨rfl,rfl⟩ := both; simpa [weight] using start.1
      · have live : 0<n ∨ 0<j := by omega
        simpa only [weight,Bool.and_eq_true,decide_eq_true_eq,if_neg both,nextGridWeight] using
          next_grid_weight n j live (ih n (by omega) live)

def siteValue (ρ : ℝ≥0) (w : SurveyPropagation.Law) (n j : ℕ) : ℝ :=
  (if n=0 then siteLogNode ρ w ((j:ℝ)/16) else siteSpectrum ρ w n ((j:ℝ)/16)) /
    (if j=0 then 64 else 32)

theorem node_value {rate ey2 psi : I} (ρ : ℝ≥0) (w : SurveyPropagation.Law) (n j : ℕ)
    (hj : j≤1024) (hr : rate.Contains (ρ:ℝ))
    (h2 : ey2.Contains (∫ p,(SurveyPropagation.logCost p)^2 ∂(w:Measure Message)))
    (hp : psi.Contains (damping ρ w n ((j:ℝ)/16))) :
    (nodeValue rate ey2 psi n j).Contains (siteValue ρ w n j) := by
  let d := if j=0 then 64 else 32
  have dp : 0<d := by dsimp [d]; split <;> decide
  have cast_d : (d:ℝ)=(if j=0 then 64 else 32) := by dsimp [d]; split <;> norm_num
  by_cases both : n=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := both
    have q := I.contains_divPos (I.contains_scale (I.contains_mul hr h2) 2) I.contains_pi constants_valid.2.2
    have v := I.contains_neg (I.contains_overNat q (by decide : 0<64))
    simp only [nodeValue,siteValue,decide_true,Bool.and_self,if_true,Nat.cast_zero,zero_div,siteLogNode] 
    convert! v using 1; push_cast; ring
  · have wh := weight_contains n j hj (by omega)
    have oo : one.Contains 1 := by simpa [one] using I.contains_whole 1
    have ne : ¬((decide (n=0) && decide (j=0))=true) := by simpa using both
    simp only [nodeValue,ne,if_false]
    by_cases z : n=0
    · subst n
      have nz : (j:ℝ)/16≠0 := div_ne_zero (by exact_mod_cast (show j≠0 by omega)) (by norm_num)
      have incl := I.contains_overNat (I.contains_mul wh (I.contains_sub hp oo)) dp
      simpa only [siteValue,siteLogNode,if_pos rfl,if_neg nz,siteSpectrum,cast_d] using! incl
    · have incl := I.contains_overNat (I.contains_mul wh hp) dp
      simpa only [siteValue,if_neg z,siteSpectrum,sub_zero,cast_d] using! incl

end SPA.SiteQuadrature
