module
public import SPAnalysis.SiteGridError
import all SPAnalysis.SiteGridError
public import SPAnalysis.FiniteMesh
import all SPAnalysis.FiniteMesh
@[expose] public section


noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace SurveyPropagation.Fourier

def finiteSite (ρ : ℝ≥0) (w : Law) (N J : ℕ) (D : ℝ) :=
  (ρ:ℝ)*(∫ p, logCost p ∂(w : Measure Message))-Real.log 2+finiteMesh (dampedSiteCell ρ w N) D J

theorem finite_site_mesh_tail (ρ : ℝ≥0) (w : Law) (hw : finiteInverse w) (N J : ℕ) {D : ℝ} (d : 0<D)
    (T1 : 1≤(J:ℝ)/D) (TN : (N:ℝ)≤(J:ℝ)/D) (cut : 2*(N:ℝ)^2≤((J:ℝ)/D)^2) :
    let T := (J:ℝ)/D
    |gridSite ρ w N D-finiteSite ρ w N J D| ≤ 9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-Real.pi*T) := by
  let T := (J:ℝ)/D
  let f := dampedSiteCell ρ w N
  let t (j : ℕ) := T+((j:ℝ)+1)/D
  let B (j : ℕ) := (1/D)/2*∑ n ∈ Finset.range (N+1), |siteSpectrum ρ w n (t j)|
  have evenS (n : ℕ) (a : ℝ) : siteSpectrum ρ w n (-a)=siteSpectrum ρ w n a := by
    simp only [siteSpectrum,density_even,damping_even]
  have even (a : ℝ) : f (-a)=f a := by
    simp only [f,dampedSiteCell,siteLogNode,neg_eq_zero,evenS]
  have h := even_mesh_remainder f d J even (site_sample_expectation ρ w hw N d).2.1
  have tail := site_mesh_high_tail ρ w N (δ:=1/D) (T:=T) (by positivity) T1 TN cut
  have sc : Summable B := by simpa only [B,t,mul_one_div] using tail.1
  have sb : (∑' j, B j)≤9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-Real.pi*T) := by
    simpa only [B,t,mul_one_div] using tail.2
  have bound (j : ℕ) : ‖2/D*f (t j)‖ ≤ B j := by
    have tp : 0<t j := by dsimp [t,T]; exact add_pos_of_nonneg_of_pos (zero_le_one.trans T1) (by positivity)
    have eqn : f (t j)=(∑ n ∈ Finset.range (N+1),siteSpectrum ρ w n (t j))/4 := by
      rw [Finset.sum_range_succ']; simp only [f,dampedSiteCell,siteLogNode,if_neg tp.ne']; ring
    rw [eqn,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos (by norm_num) d),abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have v := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs (fun n => siteSpectrum ρ w n (t j))
      (Finset.range (N+1))) (show 0≤(1/D)/2 by positivity)
    convert! v using 1 <;> (try dsimp only [B]) <;> ring
  have normS := Summable.of_nonneg_of_le (fun j => norm_nonneg (2/D*f (t j))) bound sc
  dsimp only
  rw [gridSite,finiteSite,add_sub_add_left_eq_sub,h]
  exact (norm_tsum_le_tsum_norm normS).trans ((normS.tsum_le_tsum bound sc).trans sb)

/-- All three analytical errors for the finite quadrature of the
true expected site cost under the two Poisson fields. -/
theorem finite_site_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (N J : ℕ) {D : ℝ} (d : 0<D)
    (hw : finiteInverse (productLaw (k-1) (by omega) x))
    (T1 : 1≤(J:ℝ)/D) (TN : (N:ℝ)≤(J:ℝ)/D) (cut : 2*(N:ℝ)^2≤((J:ℝ)/D)^2) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    let T := (J:ℝ)/D
    |(∫ a, siteCost a.1 a.2 ∂(fields k hk α x : Measure Pair))-finiteSite ρ w N J D| ≤
      (1/2:ℝ)^N/(N+1:ℕ)*damping ρ w N 0+
      10*Real.exp ((ρ:ℝ)*∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w : Measure Message))/(Real.exp (Real.pi*D)-1)+
      9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-Real.pi*T) := by
  dsimp only
  exact (abs_sub_le _ (gridSite _ _ N D) _).trans (add_le_add (site_grid_error k hk α x N d hw)
    (finite_site_mesh_tail _ _ hw N J d T1 TN cut))

end SurveyPropagation.Fourier
