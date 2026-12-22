module
public import ThreeSat.Hardy.Accurate
import all ThreeSat.Hardy.Accurate
@[expose] public section


/-! No boundary smoothness is required. Restrict an analytic
function to smaller closed discs and then take a bounded limit. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Hardy

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section


open ThreeSat.Reference

def inner := ball (1:ℂ) 1
structure OpenTest (f : ℝ → ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  ext : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F inner ∧
    (∀ z ∈ inner, ‖F z‖ ≤ M) ∧ (∀ x ∈ Ioc (0:ℝ) 1, F x = f x)

theorem inner_real {x : ℝ} (h : x ∈ Ioc (0:ℝ) 1) : (x:ℂ) ∈ inner := by
  rw [inner,mem_ball,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h.2)]
  linarith only [h.1]

def radial (n : ℕ) (x : ℝ) := 1-(1-1/((n:ℝ)+1))*(1-x)

theorem radial_ok (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    radial n x ∈ Ioc (0:ℝ) 1 := by
  have hn : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  have hw : (0:ℝ) ≤ 1-1/((n:ℝ)+1) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans (by norm_num))
  exact ⟨sub_pos.mpr ((mul_le_of_le_one_right hw (sub_le_self _ hx.1)).trans_lt
    (sub_lt_self _ hn)), sub_le_self _ (mul_nonneg hw (sub_nonneg.mpr hx.2))⟩

theorem radial_lim (x : ℝ) : Tendsto (fun n => radial n x) atTop (𝓝 x) := by
  have hi := (tendsto_const_nhds (x:=(1:ℝ))).sub
    (((tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (1-x))
  simpa only [sub_zero,one_mul,sub_sub_cancel] using! hi

variable {f : ℝ → ℝ} {M e : ℝ}

theorem OpenTest.restrict (h : OpenTest f M) (n : ℕ) :
    Test (f ∘ radial n) M := by
  obtain ⟨F,hd,hb,he⟩ := h.ext
  let R (z : ℂ) := 1+((1-1/((n:ℝ)+1):ℝ):ℂ)*(z-1)
  have hr (z : ℂ) (hz : z ∈ disc) : R z ∈ inner := by
    rw [disc,mem_closedBall,dist_eq_norm] at hz
    unfold R
    rw [inner,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hn := radial_ok n (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    simp only [radial,sub_zero,mul_one,sub_sub_cancel] at hn
    rw [abs_of_nonneg (sub_nonneg.mpr hn.2)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hn.2) hz).trans_lt (sub_lt_self _ hn.1)
  refine ⟨h.pos.le,F ∘ R,hd.comp (by unfold R; fun_prop) hr,
    fun z hz => hb _ (hr z hz),fun x hx => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,show R x = (radial n x:ℂ) by
    unfold R radial; push_cast; ring]
  exact he _ (radial_ok n hx)

theorem OpenTest.lim (h : OpenTest f M) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => (f ∘ radial n) x) atTop (𝓝 (f x)) := by
  obtain ⟨F,hd,_,he⟩ := h.ext
  have ht := (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds (inner_real hx))).tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (radial_lim x))
  have hi := Complex.continuous_re.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,he _ hx,fun n => he _ (radial_ok n (Ioc_subset_Icc_self hx)),
    Complex.ofReal_re] at hi
  exact hi

theorem eval_lim {Q : Rule} (h : OpenTest f M)
    (hq : ∀ p ∈ Q, location p ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => eval den Q (f ∘ radial n)) atTop (𝓝 (eval den Q f)) := by
  induction Q with
  | nil => simp
  | cons p Q ih =>
    simp only [eval_cons]
    exact ((h.lim (hq _ (List.mem_cons_self ..))).const_mul _).add
      (ih (fun q hp => hq q (List.mem_cons_of_mem _ hp)))

theorem OpenTest.bound (h : OpenTest f M) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    |f x| ≤ M := by
  obtain ⟨F,_,hb,he⟩ := h.ext
  have hh := hb x (inner_real hx)
  rwa [he x hx,Complex.norm_real,Real.norm_eq_abs] at hh

theorem OpenTest.meas (h : OpenTest f M) :
    Measurable (fun x : Factor => f x.val) := by
  obtain ⟨F,hd,_,he⟩ := h.ext
  have hc : Continuous (fun x : Factor => F x.val) :=
    hd.continuousOn.comp_continuous (by fun_prop) (fun x => inner_real x.2)
  simpa only [Function.comp_def,fun x : Factor => he _ x.2,Complex.ofReal_re] using
    Complex.measurable_re.comp hc.measurable

variable {μ : Measure Factor} [IsProbabilityMeasure μ] {Q : Rule}

theorem estimate (h : OpenTest f M) (hq : Good Q) (hc : Reference.Accurate μ Q e) :
    |(∫ x, f (x:ℝ) ∂μ)-average den Q f| ≤ e*M := by
  have ht : Tendsto (fun n => ∫ x, (f ∘ radial n) (x:ℝ) ∂μ) atTop (𝓝 (∫ x, f (x:ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (h.restrict n).meas.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact (h.restrict n).bound (Ioc_subset_Icc_self x.2))
      (ae_of_all _ fun x => h.lim x.2)
  have hs := (eval_lim (Q:=Q) h (fun _ hp => hq.loc hp)).div_const (mass Q:ℝ)
  exact le_of_tendsto (ht.sub hs).abs (Eventually.of_forall fun n => hc (h.restrict n) h.pos)

end
end ThreeSat.Hardy
