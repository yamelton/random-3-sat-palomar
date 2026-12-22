module
public import ThreeSat.Mellin.Real
import all ThreeSat.Mellin.Real
@[expose] public section


/-! Recover polynomial columns from values of a generating function.
The weak limit argument works for measures of infinite mass. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

variable {S : Type} [MeasurableSpace S] {μ : Measure S} {f g : S → ℂ}

structure Good (μ : Measure S) (f : S → ℂ) : Prop where
  meas : Measurable f
  int : Integrable (fun z => ‖f z‖^2) μ

def size (μ : Measure S) (f : S → ℂ) := ∫ z, ‖f z‖^2 ∂μ

def test (μ : Measure S) (f g : S → ℂ) := ∫ z, f z * g z ∂μ

theorem Good.zero (μ : Measure S) : Good μ (fun _ => 0) := by
  refine ⟨measurable_const,?_⟩
  simp

theorem Good.conjugate (h : Good μ f) : Good μ (fun z => conj (f z)) :=
  ⟨Complex.continuous_conj.measurable.comp h.meas,by simpa using h.int⟩

theorem Good.prod (h : Good μ f) (j : Good μ g) :
    Integrable (fun z => f z*g z) μ := by
  refine (h.int.add j.int).mono' (h.meas.mul j.meas).aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  rw [norm_mul,Pi.add_apply]
  nlinarith only [sq_nonneg (‖f z‖-‖g z‖),sq_nonneg (‖f z‖),sq_nonneg (‖g z‖)]

theorem Good.sub (h : Good μ f) (j : Good μ g) : Good μ (fun z => f z-g z) := by
  have hm := h.meas.sub j.meas
  refine ⟨hm,((h.int.add j.int).const_mul 2).mono' ((hm.norm.pow_const _).aestronglyMeasurable)
    (ae_of_all _ ?_)⟩
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply]
  nlinarith only [sq_nonneg (‖f z‖-‖g z‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f z) (g z)) 2]

theorem Good.scale (h : Good μ f) (a : ℂ) : Good μ (fun z => a*f z) :=
  ⟨measurable_const.mul h.meas,by simp_rw [norm_mul,mul_pow]; exact h.int.const_mul _⟩

theorem self_test (μ : Measure S) (f : S → ℂ) :
    test μ f (fun z => conj (f z)) = (size μ f:ℂ) := by
  simp only [test,size,Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal]

theorem conj_test (μ : Measure S) (f g : S → ℂ) :
    test μ f (fun z => conj (g z)) = conj (test μ g (fun z => conj (f z))) := by
  simp only [test,← integral_conj,map_mul,starRingEnd_self_apply,mul_comm]

variable {u : ℕ → S → ℂ} {B : ℝ}

theorem Good.limit (hu : ∀ i, Good μ (u i)) (hb : ∀ i, size μ (u i) ≤ B)
    (hf : Measurable f) (hl : ∀ z, Tendsto (fun i => u i z) atTop (𝓝 (f z))) :
    Good μ f := by
  refine ⟨hf,((hf.norm.pow_const _).aestronglyMeasurable),?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  let v (i : ℕ) (z : S) := ENNReal.ofReal (‖u i z‖^2)
  have he (z : S) : ENNReal.ofReal (‖f z‖^2) = liminf (fun i => v i z) atTop :=
    (ENNReal.tendsto_ofReal ((hl z).norm.pow 2)).liminf_eq.symm
  simp_rw [he]
  refine ((lintegral_liminf_le (μ := μ) (f := v)
    (fun i => ((hu i).meas.norm.pow_const _).ennreal_ofReal)).trans
      (liminf_le_of_le ?_ ?_)).trans_lt (ENNReal.ofReal_lt_top (r := B))
  · exact ⟨⊥,Eventually.of_forall fun _ => bot_le⟩
  intro b h
  obtain ⟨i,hi⟩ := h.exists
  unfold v at hi
  rw [← ofReal_integral_eq_lintegral_ofReal (hu i).int
    (ae_of_all _ fun _ => sq_nonneg _)] at hi
  exact hi.trans (ENNReal.ofReal_le_ofReal (hb i))

theorem weak (hu : ∀ i, Good μ (u i)) (hb : ∀ i, size μ (u i) ≤ B)
    (hf : Good μ f) (hl : ∀ z, Tendsto (fun i => u i z) atTop (𝓝 (f z)))
    (hg : Good μ g) :
    Tendsto (fun i => test μ (u i) g) atTop (𝓝 (test μ f g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let T := |B| + |size μ f| + 1
  let k := ε/2/T
  have ht : 0 < T := by unfold T; positivity
  have hk : 0 < k := by unfold k; positivity
  let r (i : ℕ) (z : S) := max (‖u i z*g z-f z*g z‖-k*(‖u i z‖^2+‖f z‖^2)) 0
  have hm (i : ℕ) : Measurable (r i) := by
    have := (hu i).meas
    have := hf.meas
    have := hg.meas
    unfold r
    fun_prop
  have hd (i : ℕ) (z : S) : ‖r i z‖ ≤ (1/k)*‖g z‖^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have he := norm_sub_le (u i z*g z) (f z*g z)
    rw [norm_mul,norm_mul] at he
    rw [div_mul_eq_mul_div 1 k,le_div_iff₀ hk]
    nlinarith only [sq_nonneg (2*k*‖u i z‖-‖g z‖),sq_nonneg (2*k*‖f z‖-‖g z‖),
      sq_nonneg ‖g z‖,mul_le_mul_of_nonneg_right he hk.le]
  have hr : Tendsto (fun i => ∫ z, r i z ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _ : S, (0:ℝ) ∂μ) = 0 by simp]
    refine tendsto_integral_of_dominated_convergence _
      (fun i => (hm i).aestronglyMeasurable) (hg.int.const_mul (1/k))
      (fun i => ae_of_all _ (hd i)) (ae_of_all _ ?_)
    intro z
    have h := ((((hl z).mul_const (g z)).sub_const (f z*g z)).norm.sub
      ((((hl z).norm.pow 2).add_const (‖f z‖^2)).const_mul k)).max
        (tendsto_const_nhds (x := (0:ℝ)))
    have hh := mul_nonneg hk.le (add_nonneg (sq_nonneg ‖f z‖) (sq_nonneg ‖f z‖))
    simpa only [sub_self,norm_zero,zero_sub,max_eq_right (neg_nonpos.mpr hh)] using h
  filter_upwards [hr.eventually (gt_mem_nhds (half_pos hε))] with i hi
  have hi' := (hg.int.const_mul (1/k)).mono' (hm i).aestronglyMeasurable (ae_of_all _ (hd i))
  have hs := (hu i).prod hg
  have hh := hf.prod hg
  have hm' := ((hu i).int.add hf.int).const_mul k
  rw [dist_eq_norm,test,test,← integral_sub hs hh]
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono (hs.sub hh).norm
    (hi'.add hm') (fun z => ?_)).trans_lt ?_)
  · change ‖u i z*g z-f z*g z‖ ≤ r i z+k*(‖u i z‖^2+‖f z‖^2)
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  change (∫ z, r i z + k*((fun z => ‖u i z‖^2)+(fun z => ‖f z‖^2)) z ∂μ) < ε
  rw [integral_add hi' hm',integral_const_mul]
  simp only [Pi.add_apply,integral_add (hu i).int hf.int]
  have he : size μ (u i) + size μ f ≤ T :=
    (add_le_add ((hb i).trans (le_abs_self _)) (le_abs_self _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have he' := mul_le_mul_of_nonneg_left he hk.le
  rw [show k*T=ε/2 by unfold k; field_simp] at he'
  change (∫ z, r i z ∂μ)+k*(size μ (u i)+size μ f) < ε
  exact (add_lt_add_of_lt_of_le hi he').trans_eq (add_halves ε)

end ThreeSat.Binomial
