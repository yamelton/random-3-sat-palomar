module
public import SPAnalysis.CheckedExpNeg
import all SPAnalysis.CheckedExpNeg
public import SPAnalysis.Resolvent
import all SPAnalysis.Resolvent
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.I

theorem valid_factors {p q : I} (h : ok (mul p q)=true) : ok p=true ∧ ok q=true := by
  by_cases a : ok p=true
  · by_cases b : ok q=true
    · exact ⟨a,b⟩
    · have qf : ok q=false := by simpa using b
      have eqn : mul p q=invalid := by simp [mul,qf]
      rw [eqn] at h; contradiction
  · have pf : ok p=false := by simpa using a
    have eqn : mul p q=invalid := by simp [mul,pf]
    rw [eqn] at h; contradiction

theorem valid_divisors {p q : I} (h : ok (divPos p q)=true) : ok p=true ∧ 0<q.lo := by
  obtain ⟨a,b⟩ := valid_factors h
  refine ⟨a,?_⟩
  by_contra! bad
  have eqn : recipPos q=invalid := by simp [recipPos,show ¬0<q.lo by omega]
  rw [eqn] at b; contradiction

theorem contains_minI {a b : I} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (ThreeBox.minI a b).Contains (min x y) := by
  simp only [ThreeBox.minI,valid_of_contains ha,valid_of_contains hb,Bool.and_self,if_true,Contains,lower,upper,
    Int.cast_min,←min_div_div_right unit_pos.le]
  exact ⟨min_le_min ha.1 hb.1,min_le_min ha.2 hb.2⟩

theorem contains_maxI {a b : I} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (maxI a b).Contains (max x y) := by
  simp only [maxI,valid_of_contains ha,valid_of_contains hb,Bool.and_self,if_true,Contains,lower,upper,
    Int.cast_max,←max_div_div_right unit_pos.le]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

theorem upper_mem {v : I} (h : ok v=true) : v.Contains v.upper := by
  have hh : v.lo≤v.hi := of_decide_eq_true h
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hh) unit_pos.le,le_rfl⟩

end SPA.I
namespace SPA.Global

theorem transformed_value {p q a y : I} {σ τ r z : ℝ} (hs : p.Contains σ) (ht : q.Contains τ)
    (hr : a.Contains r) (hy : y.Contains z) (valid : ok (transformedDamping p q a y)=true) :
    (transformedDamping p q a y).Contains (resolventFactor σ τ (Real.exp (r*min 0 z))) := by
  let f := expNeg (mul a (ThreeBox.minI zero y))
  have d : ok (mul (sub p q) f)=true ∧ 0<(sub p (mul q f)).lo := I.valid_divisors valid
  have val := (I.valid_factors d.1).2
  have zi : zero.Contains (0:ℝ) := by simpa [zero] using I.contains_whole 0
  have h := I.contains_expNeg (I.contains_mul hr (I.contains_minI zi hy)) val
  exact I.contains_divPos (I.contains_mul (I.contains_sub hs ht) h) (I.contains_sub hs (I.contains_mul ht h)) d.2

theorem resolvent_mono {σ τ x y : ℝ} (t0 : 0≤τ) (st : τ<σ) (x1 : x≤y) (y1 : y≤1) :
    resolventFactor σ τ x ≤ resolventFactor σ τ y := by
  have dy : 0<σ-τ*y := by linarith only [mul_le_of_le_one_right t0 y1,st]
  have dx : 0<σ-τ*x := by linarith only [mul_le_mul_of_nonneg_left x1 t0,dy]
  have hh := mul_nonneg (mul_nonneg (t0.trans_lt st).le (sub_pos.mpr st).le) (sub_nonneg.mpr x1)
  exact (div_le_div_iff₀ dx dy).2 (by nlinarith only [hh])

/-- From an upper bound on the real warning transform, the executable
gives an upper bound for the resolvent weight of the actual SP fields. -/
theorem transformed_upper (rate : ℝ≥0) (w : SurveyPropagation.Law) (n : ℕ) (t : ℝ) {p q a y : I} {σ τ z : ℝ}
    (t0 : 0≤τ) (st : τ<σ) (hs : p.Contains σ) (ht : q.Contains τ)
    (hr : a.Contains (2*(rate:ℝ))) (hy : y.Contains z)
    (input : (∫ u,mark (node n t) u ∂(w:Measure Message)).re-1≤z)
    (valid : ok (transformedDamping p q a y)=true) :
    resolventFactor σ τ (damping rate w n t) ≤ (transformedDamping p q a y).upper := by
  have c := transformed_value hs ht hr hy valid
  have w0 := Real.exp_le_one_iff.mp (damping_le_one 1 w n t)
  have f0 : (∫ u,mark (node n t) u ∂(w:Measure Message)).re-1 ≤ 0 := by
    norm_num only [NNReal.coe_one,mul_one] at w0
    linarith only [w0]
  refine (resolvent_mono t0 st (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_min f0 input) (by positivity)))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left 0 z)))).trans c.2

end SPA.Global

