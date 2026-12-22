module
public import SPAnalysis.ResponseVariation
import all SPAnalysis.ResponseVariation
public import SPAnalysis.ResponseSeries
import all SPAnalysis.ResponseSeries
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology Interval BigOperators

namespace SurveyPropagation.Response

private def freeWeight (z : Pair) : ℝ := (z.1:ℝ)*(z.2:ℝ)/ normalizer z.1 z.2

private theorem free_props (z : Pair) : 0 ≤ freeWeight z ∧ freeWeight z ≤ (z.1:ℝ) ∧
    (root z.1 z.2:ℝ)+(root z.2 z.1:ℝ)+freeWeight z=1 := by
  have a := z.1.2; have b := z.2.2
  have den := normalizer_pos z.1 z.2
  have symm : normalizer z.2 z.1=normalizer z.1 z.2 := by unfold normalizer; ring
  refine ⟨div_nonneg (mul_nonneg a.1.le b.1.le) den.le,?_,?_⟩
  · apply (div_le_iff₀ den).2
    exact mul_le_mul_of_nonneg_left (show (z.2:ℝ) ≤ normalizer z.1 z.2 by
      unfold normalizer; nlinarith only [mul_nonneg a.1.le (sub_nonneg.mpr b.2)]) a.1.le
  · unfold root freeWeight
    dsimp only
    rw [symm]
    field_simp [den.ne']; unfold normalizer; ring

private theorem oriented (z : Pair) (p : Message) (r : ℕ) :
    rootTest r (addMark false z p) + rootTest r (addMark true z p) =
      (((root z.1 z.2:ℝ)+freeWeight z*(p:ℝ))/(1-(root z.2 z.1:ℝ)*(p:ℝ)))^r+
      (((root z.1 z.2:ℝ)*(1-(p:ℝ)))/(1-(root z.1 z.2:ℝ)*(p:ℝ)))^r := by
  have den := (normalizer_pos z.1 z.2).ne'
  have den' := (normalizer_pos z.2 z.1).ne'
  have d₁ := (normalizer_pos z.1 (SurveyPropagation.insert z.2 p)).ne'
  have d₂ := (normalizer_pos (SurveyPropagation.insert z.1 p) z.2).ne'
  have pd (q : Message) : 1-(q:ℝ)*(p:ℝ) ≠ 0 := by
    have h := mul_le_of_le_one_right q.2.1 p.2.2.le
    linarith only [h,q.2.2]
  have e₁ := pd (root z.2 z.1); have e₂ := pd (root z.1 z.2)
  simp only [rootTest,addMark,Bool.false_eq_true,if_false,if_true]
  congr 1 <;> apply congrArg (· ^r) <;>
    apply (eq_div_iff (by first | exact e₁ | exact e₂)).2 <;>
    simp only [root,freeWeight] <;>
    field_simp [den,den',d₁,d₂] <;> unfold normalizer SurveyPropagation.insert <;> dsimp only <;> ring

def rhs (r : ℕ) (z : Pair) (p : Message) : ℝ :=
  rootTest r (addMark false z p)+rootTest r (addMark true z p)

private theorem integrated_series {B : ℕ → ℝ} (cap : ∀ h, |B h| ≤ 2) (v : Law) (hv : finiteInverse v)
    {f : Message → ℝ} (ev : ∀ p : Message, HasSum (fun h => B h*(p:ℝ)^h) (f p)) :
    HasSum (fun h => B h*moment v h) (∫ p, f p ∂(v : Measure Message)) := by
  let F (h : ℕ) (p : Message) := B h*(p:ℝ)^h
  have int (h : ℕ) : Integrable (F h) (v : Measure Message) :=
    (integrable_monomial v h).const_mul _
  have nrm (h : ℕ) : (∫ p, ‖F h p‖ ∂(v : Measure Message)) = |B h| * moment v h := by
    have eqn (p : Message) : ‖F h p‖ = |B h| * (p:ℝ)^h := by
      change ‖B h * (p:ℝ)^h‖ = _; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg p.2.1 _)]
    simp_rw [eqn]
    exact integral_const_mul (μ := (v : Measure Message)) |B h| (fun p : Message => (p:ℝ)^h)
  have ub (h : ℕ) : (∫ p, ‖F h p‖ ∂(v : Measure Message)) ≤ 2*moment v h := by
    rw [nrm]; exact mul_le_mul_of_nonneg_right (cap h) (moment_nonneg _ _)
  have sm := Summable.of_nonneg_of_le (fun h => integral_nonneg fun p => norm_nonneg ((F h) p)) ub
    ((hasSum_moments v hv).summable.mul_left 2)
  have hc := hasSum_integral_of_summable_integral_norm int sm
  have eqn (p : Message) : (∑' h, F h p) = f p := (ev p).tsum_eq
  simp_rw [eqn] at hc
  exact hc.congr_fun fun h => (integral_const_mul (μ := (v : Measure Message)) (B h) (fun p : Message => (p:ℝ)^h)).symm

/-- The coefficients produce the integrated warning-moment series at each
fixed pair of fields. The representation also retains the two real maps. -/
theorem field_expansion (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v)
    (z : Pair) (r : ℕ) :
    ∃ (q s w : ℝ) (B : ℕ → ℝ), 0 ≤ q ∧ q < 1 ∧ 0 ≤ s ∧ s < 1 ∧ 0 ≤ w ∧ w ≤ (z.1:ℝ) ∧
      q+s+w=1 ∧ (∀ h, |B h| ≤ 2) ∧ B 1=(r:ℝ)*q^(r-1)*w*(1-q) ∧
      (∀ p : Message, HasSum (fun h => B h*(p:ℝ)^h)
        (((q+w*(p:ℝ))/(1-s*(p:ℝ)))^r+(q*(1-(p:ℝ))/(1-q*(p:ℝ)))^r)) ∧
      HasSum (fun h => B h*(moment v h-moment u h))
        ((∫ p, rhs r z p ∂(v : Measure Message))-(∫ p, rhs r z p ∂(u : Measure Message))) := by
  let q := root z.1 z.2
  let s := root z.2 z.1
  obtain ⟨w0,wa,sum⟩ := free_props z
  obtain ⟨B,cap,first,hs⟩ := insertion_series r q.2.1 q.2.2 s.2.1 s.2.2 w0 sum
  have ev (p : Message) : HasSum (fun h => B h*(p:ℝ)^h) (rhs r z p) := by
    unfold rhs; rw [oriented]; exact hs p
  exact ⟨q,s,freeWeight z,B,q.2.1,q.2.2,s.2.1,s.2.2,w0,wa,sum,cap,first,hs,
    ((integrated_series cap v hv ev).sub (integrated_series cap u hu ev)).congr_fun (fun h => by ring)⟩

def tailGap (u v : Law) : ℝ := ∑' i, |moment v (i+2)-moment u (i+2)|

theorem tailGap_summable (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v) :
    Summable (fun i => |moment v (i+2)-moment u (i+2)|) := by
  apply (summable_nat_add_iff (f := fun i => |moment v i-moment u i|) 2).mpr
  exact ((hasSum_moments v hv).summable.sub (hasSum_moments u hu).summable).abs

theorem fixed_field (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v)
    (z : Pair) (r : ℕ) :
    |(∫ p, rhs r z p ∂(v : Measure Message))-(∫ p, rhs r z p ∂(u : Measure Message))| ≤
      (r:ℝ)*(z.1:ℝ)*|moment v 1-moment u 1|+2*tailGap u v := by
  let q := root z.1 z.2
  let s := root z.2 z.1
  obtain ⟨w0,wa,sum⟩ := free_props z
  obtain ⟨B,cap,first,hs⟩ := insertion_series r q.2.1 q.2.2 s.2.1 s.2.2 w0 sum
  have ev (p : Message) : HasSum (fun h => B h*(p:ℝ)^h) (rhs r z p) := by
    unfold rhs; rw [oriented]; exact hs p
  let d (h : ℕ) := moment v h-moment u h
  have eqn : HasSum (fun h => B h*d h)
    ((∫ p, rhs r z p ∂(v : Measure Message))-(∫ p, rhs r z p ∂(u : Measure Message))) := by
    exact ((integrated_series cap v hv ev).sub (integrated_series cap u hu ev)).congr_fun (fun h => by dsimp [d]; ring)
  have sm := eqn.summable
  have st := (summable_nat_add_iff 2).mpr sm
  have split := sm.sum_add_tsum_nat_add 2
  have d0 : d 0 = 0 := by simp [d,moment]
  rw [←eqn.tsum_eq,←split,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [d0,mul_zero,add_zero,zero_add]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · have c : |B 1| ≤ (r:ℝ)*(z.1:ℝ) := by
      have qp : 0 ≤ (q:ℝ)^(r-1) := pow_nonneg q.2.1 _
      have c₀ : 0 ≤ (r:ℝ)*(q:ℝ)^(r-1)*freeWeight z := mul_nonneg (mul_nonneg (by positivity) qp) w0
      rw [first,abs_of_nonneg (mul_nonneg c₀ (sub_nonneg.mpr q.2.2.le))]
      have qpow := pow_le_one₀ q.2.1 q.2.2.le (n := r-1)
      calc
        _ ≤ (r:ℝ)*(q:ℝ)^(r-1)*freeWeight z :=
          mul_le_of_le_one_right c₀ (sub_le_self _ q.2.1)
        _ ≤ (r:ℝ)*(1:ℝ)*(z.1:ℝ) := by gcongr
        _ = _ := by ring
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right c (abs_nonneg _)
  · have bound (i : ℕ) : |B (i+2)*d (i+2)| ≤ 2*|d (i+2)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (cap _) (abs_nonneg _)
    have ta := (tailGap_summable u v hu hv).mul_left (2:ℝ)
    have p := st.abs.tsum_le_tsum bound ta
    rw [tsum_mul_left] at p
    have nt := norm_tsum_le_tsum_norm (f := fun i : ℕ => B (i+2)*d (i+2)) (by simpa only [Real.norm_eq_abs] using st.abs)
    simp only [Real.norm_eq_abs] at nt
    exact nt.trans p

end SurveyPropagation.Response
