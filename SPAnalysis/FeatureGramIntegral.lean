module
public import SPAnalysis.CheckedGramEntry
import all SPAnalysis.CheckedGramEntry
public import SPAnalysis.SingularLimits
import all SPAnalysis.SingularLimits
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation.Fourier
namespace SPA.Global

private theorem gram_power_int (n h : ℕ) :
    IntegrableOn (fun t : ℝ => t^h*gramWeight n t) (Ioi 0) := by
  by_cases nz : n=0
  · subst n
    refine ((weighted_density_pos_integrable 2 h (by decide)).const_mul 2).congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    simp only [gramWeight,if_true,Pi.mul_apply]
    have e := recurrence0 t (ne_of_gt ht)
    linarith only [congrArg (fun u : ℝ => t^h*u) e]
  · simpa only [gramWeight,if_neg nz] using weighted_density_pos_integrable n h (Nat.pos_of_ne_zero nz)

/-- Integrate a polynomial against a weight with finite moments,
allowing an additional monomial factor on both sides. -/
private theorem list_integral (w : ℝ → ℝ) (pw : ∀ h : ℕ, IntegrableOn (fun t : ℝ => t^h*w t) (Ioi 0))
    (s b : ℕ) (xs : List ℝ) :
    let f (t : ℝ) := polynomialValue t xs*(t^(s+b)*w t)
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)=
      realFold (fun h x => x*∫ t in Ioi (0:ℝ), t^(s+h)*w t) b xs := by
  dsimp only
  induction xs generalizing b with
  | nil => simp [polynomialValue,realFold]
  | cons a xs ih =>
    obtain ⟨ii,h⟩ := ih (b+1)
    have e (t : ℝ) : polynomialValue t (a::xs)*(t^(s+b)*w t)=
      a*(t^(s+b)*w t)+polynomialValue t xs*(t^(s+(b+1))*w t) := by
      rw [polynomialValue,←Nat.add_assoc,pow_succ]; ring
    rw [funext e]; refine ⟨((pw _).const_mul a).add ii,?_⟩
    rw [integral_add (f:=fun t : ℝ => a*(t^(s+b)*w t))
      (g:=fun t : ℝ => polynomialValue t xs*(t^(s+(b+1))*w t)) ((pw _).const_mul a) ii,integral_const_mul,h]
    rfl

private theorem fold_scale (c : ℝ) (f : ℕ → ℝ → ℝ) (i : ℕ) (p : List ℝ) :
    realFold (fun h y => c*f h y) i p=c*realFold f i p := by
  induction p generalizing i with
  | nil => simp [realFold]
  | cons a s ih => rw [realFold,realFold,ih,mul_add]

private theorem fold_congr (a b : ℕ → ℝ → ℝ) (h : ∀ i x,a i x=b i x) (i : ℕ) (p : List ℝ) :
    realFold a i p=realFold b i p := by rw [funext fun n => funext (h n)]

theorem gram_integral_expression (n : ℕ) (xs ys : List ℝ) :
    (∫ t in Ioi (0:ℝ), polynomialValue t xs*polynomialValue t ys*gramWeight n t)=
      realFold (fun i x => realFold (fun j y => x*y*gramMoment n (i+j)) 0 ys) 0 xs := by
  let w (t : ℝ) := polynomialValue t ys*gramWeight n t
  have inner (h : ℕ) : IntegrableOn (fun t : ℝ => t^h*w t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), t^h*w t)=realFold (fun j y => y*gramMoment n (h+j)) 0 ys := by
    have l := list_integral _ (gram_power_int n) h 0 ys
    simpa only [w,Nat.add_zero,gramMoment,mul_left_comm] using l
  have l := (list_integral w (fun h => (inner h).1) 0 0 xs).2
  simp only [Nat.zero_add,pow_zero,one_mul] at l
  have lp : (∫ t in Ioi (0:ℝ), polynomialValue t xs*polynomialValue t ys*gramWeight n t)=
      realFold (fun i x => x*∫ t in Ioi (0:ℝ), t^i*w t) 0 xs := by
    simpa only [w,mul_assoc] using l
  rw [lp]; apply fold_congr; intro i x
  rw [(inner i).2,←fold_scale]
  apply fold_congr; intro j y; ring

/-- A successful full Gram entry encloses the integral of the product
of the actual two binomial coefficient features. This includes mode zero. -/
theorem checked_full_gram (n d : ℕ) (r s : Fin d)
    (valid : ok (gramEntry (features n d)[r.val]! (features n d)[s.val]! (evenMoments n d))=true) :
    (gramEntry (features n d)[r.val]! (features n d)[s.val]! (evenMoments n d)).Contains
      (∫ t in Ioi (0:ℝ), (coefficient (node n t) (r.val+1)).re*(coefficient (node n t) (s.val+1)).re*density n t) := by
  have e := gram_entry_terms n d _ _ (checked_feature_coefficients n d r) (checked_feature_coefficients n d s) valid
  rw [←gram_integral_expression] at e
  convert e using 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  rw [row_value n r.val ht,row_value n s.val ht]
  by_cases nz : n=0
  · subst n; simp only [gramFeature,gramWeight,if_true]; field_simp [(ne_of_gt ht : t≠0)]
  · simp only [gramFeature,gramWeight,if_neg nz]

end SPA.Global
