module
public import SPAnalysis.ResidualScalars
import all SPAnalysis.ResidualScalars
public import SPAnalysis.ResidualTail
import all SPAnalysis.ResidualTail
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation
open scoped NNReal
namespace SPA.MomentQuadrature
open SiteQuadrature
set_option maxRecDepth 8000

/-- The finite residual calculation bounds the infinite squared
distance to a printed trial for any law with the indicated moments. -/
theorem checked_residual (r : Trial) (hr : r∈trials) (hk : 5≤r.k)
    (z : SurveyPropagation.Law) (y : Array I) {R : ℕ} (rp : 0<R)
    (images : ∀ j<R,y[j]!.Contains (SurveyPropagation.moment z (j+1))) :
    ∃ d : ℝ, (residual r y R).Contains d ∧
      squaredDistance (residualWeight r.k) z (printedLaw r hr) ≤ d := by
  let x := printedLaw r hr
  let m := r.k-2
  let diff (j : ℕ) := SurveyPropagation.moment z (j+1)-SurveyPropagation.moment x (j+1)
  let head (j : ℕ) := (headCeiling r.k j)^m*(diff j)^2/((j:ℝ)+1)
  let v := max (SurveyPropagation.moment z R) (SurveyPropagation.moment x (R+1))
  have mp : 0< m := by dsimp [m]; omega
  have hbox : (sum R fun j =>
      let d := sub y[j]! (moment (atoms r) (j+1))
      overNat (mul (powI (momentCeiling r.k (j+1)) m) (mul d d)) (j+1)).Contains
      (∑ j ∈ Finset.range R,head j) := by
    apply packed_sum; intro j hj
    have d := I.contains_sub (images j hj) (trial_moment r hr (j+1))
    have inc := I.contains_overNat (I.contains_mul (I.contains_powI (head_contains r.k j) m)
      (I.contains_mul d d)) (Nat.zero_lt_succ j)
    simpa only [head,diff,x,Nat.cast_add_one,pow_two] using inc
  have pR := images (R-1) (by omega)
  rw [show R-1+1=R by omega] at pR
  have upper : SurveyPropagation.moment z R≤1 := by
    simpa [SurveyPropagation.moment] using moment_antitone z (Nat.zero_le R)
  have clipped := I.contains_cap pR 0 unit (by simpa using moment_nonneg z R)
    (by simpa only [div_self I.unit_pos.ne'] using upper)
  have vbox := I.contains_maxI clipped (trial_moment r hr (R+1))
  have inv := I.contains_rat 1 (R:ℤ) (by exact_mod_cast rp)
  have tail := I.contains_overNat (I.contains_mul (I.contains_mul vbox vbox) (I.contains_powI inv m)) mp
  let d := (∑ j ∈ Finset.range R,head j) + v^2*(1/(R:ℝ))^m/(m:ℝ)
  refine ⟨d,?_,?_⟩
  · simpa only [d,v,residual,x,m,pow_two,Int.cast_one,Int.cast_natCast] using I.contains_add hbox tail
  · have dist := distance_head_tail z x m R mp rp (residualCap r.k) (residual_cap_nonneg r.k)
      (fun j _ => residual_cap_tail r.k j) v (le_max_left ..) (le_max_right ..)
    apply dist.trans
    apply add_le_add_left
    apply Finset.sum_le_sum; intro j _
    have a := pow_le_pow_left₀ (residual_cap_nonneg r.k j) (head_dominates r.k j) m
    have b := mul_le_mul_of_nonneg_right a (sq_nonneg (diff j))
    change _≤head j
    dsimp only [head,diff] at *
    convert! div_le_div_of_nonneg_right b (by positivity : 0≤(j:ℝ)+1) using 1 <;> ring

end SPA.MomentQuadrature
