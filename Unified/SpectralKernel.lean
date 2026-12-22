module
public import Unified.SpectralSeries
import all Unified.SpectralSeries
@[expose] public section


/-!
The fixed-count two-insertion calculation suffices to obtain the
exponential integral in Lemma B.1. In particular neither an exchange
of signed series with an infinite measure nor a differentiability
assertion about the original measure-valued interpolation is an input.
-/

open Set MeasureTheory Filter
noncomputable section
namespace Stationarity.PoissonMix

theorem pmf_moment (L z : ℝ) :
    HasSum (fun n => pmf L n * z^n) (Real.exp (L * (z-1))) := by
  have e : HasSum (fun n : ℕ => (L*z)^n / (n.factorial:ℝ)) (Real.exp (L*z)) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  rw [show L*(z-1) = -L + L*z by ring,Real.exp_add]
  refine (e.mul_left (Real.exp (-L))).congr_fun ?_
  intro n
  simp only [pmf, mul_pow]
  ring

theorem pmf_sum (L : ℝ) : HasSum (pmf L) 1 := by simpa using pmf_moment L 1

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem poisson_integral {L : ℝ} (hL : 0 ≤ L)
    {z g : Ω → ℝ} (hz : Measurable z) (hg : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, |z x| ≤ 1) :
    HasSum (fun n => pmf L n * ∫ x, z x ^ n * g x ∂μ)
      (∫ x, Real.exp (L * (z x - 1)) * g x ∂μ) := by
  let f (n : ℕ) (x : Ω) := pmf L n * (z x^n * g x)
  let b (n : ℕ) (x : Ω) := pmf L n * ‖g x‖
  have hf : ∀ n, AEStronglyMeasurable (f n) μ :=
    fun n => ((hz.pow_const n).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).const_mul _
  have bound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b n x := by
    intro n
    filter_upwards [hb] with x hx
    have hc : 0 ≤ pmf L n := by unfold pmf; positivity
    simp only [f,b,norm_mul,Real.norm_eq_abs,abs_of_nonneg hc,abs_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)) hc
  have hs : ∀ x, HasSum (fun n => b n x) ‖g x‖ := by
    intro x
    simpa [b] using (pmf_sum L).mul_right ‖g x‖
  have hi : Integrable (fun x => ∑' n, b n x) μ := by
    simpa only [fun x => (hs x).tsum_eq] using hg.norm
  have ht : ∀ᵐ x ∂μ, HasSum (fun n => f n x) (Real.exp (L * (z x - 1)) * g x) :=
    Eventually.of_forall fun x => by
      simpa only [f,mul_assoc] using (pmf_moment L (z x)).mul_right (g x)
  have he := hasSum_integral_of_dominated_convergence b hf bound
    (Eventually.of_forall fun x => (hs x).summable) hi ht
  simpa only [f, integral_const_mul] using he

def blend (t : ℝ) (a b : Ω → ℝ) (x : Ω) := (1-t) * a x + t * b x

theorem blend_bound {a b : Ω → ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : ∀ᵐ x ∂μ, |a x| ≤ 1) (hb : ∀ᵐ x ∂μ, |b x| ≤ 1) :
    ∀ᵐ x ∂μ, |blend t a b x| ≤ 1 := by
  filter_upwards [ha,hb] with x hax hbx
  unfold blend
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hax)
    (mul_le_of_le_one_right ht.1 hbx)).trans (by linarith)

theorem mix_integral {H : Table} {a b g : Ω → ℝ}
    (ma : Measurable a) (mb : Measurable b) (hg : Integrable g μ)
    (ha : ∀ᵐ x ∂μ, |a x| ≤ 1) (hb : ∀ᵐ x ∂μ, |b x| ≤ 1)
    (eq : ∀ i j, H i j = ∫ x, a x ^ i * b x ^ j * g x ∂μ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n i j : ℕ) :
    mix H n i j t = ∫ x, a x ^ i * b x ^ j * blend t a b x ^ n * g x ∂μ := by
  have mc : Measurable (blend t a b) := by unfold blend; fun_prop
  have hi : ∀ l p q : ℕ, Integrable
      (fun x => a x ^ p * b x ^ q * blend t a b x ^ l * g x) μ := by
    intro l p q
    refine hg.norm.mono' ?_ ?_
    · exact (((ma.pow_const p).mul (mb.pow_const q)).mul (mc.pow_const l)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable
    filter_upwards [ha,hb,blend_bound ht ha hb] with x hax hbx hcx
    rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
    refine mul_le_of_le_one_left (norm_nonneg (g x)) ?_
    exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hax)
      (by positivity) (pow_le_one₀ (abs_nonneg _) hbx))
      (by positivity) (pow_le_one₀ (abs_nonneg _) hcx)
  induction n generalizing i j with
  | zero => simp [mix,eq]
  | succ n ih =>
    rw [mix,ih,ih,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hi n (i+1) j).const_mul (1-t)) ((hi n i (j+1)).const_mul t)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [pow_succ,blend]
    ring

/-- The remaining integral identity is at each *finite* count, without a
Poisson background. Multipliers a and b are the real parts of the
one-warning transforms after averaging the fair sign. -/
structure Kernel (H : Table) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [sf : SFinite μ]
  a : Ω → ℝ
  b : Ω → ℝ
  ma : Measurable a
  mb : Measurable b
  ha : ∀ᵐ x ∂μ, |a x| ≤ 1
  hb : ∀ᵐ x ∂μ, |b x| ≤ 1
  square : Integrable (fun x => (b x - a x)^2) μ
  identity : ∀ i j, delta (delta H) i j =
    ∫ x, a x ^ i * b x ^ j * (b x - a x)^2 ∂μ

attribute [instance] Kernel.meas Kernel.sf

def exponent (L : ℝ) (a : Ω → ℝ) (x : Ω) := L * (a x - 1)

namespace Kernel
variable {H : Table} (D : Kernel H) {L : ℝ}

theorem representation (hL : 0 ≤ L) (h : Growth H)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (path L h).V t = expPath D.μ (exponent L D.a) (exponent L D.b) t := by
  let g (x : D.Ω) := (D.b x - D.a x)^2
  have E : ∀ n : ℕ, mix (delta (delta H)) n 0 0 t =
      ∫ x, blend t D.a D.b x ^ n * g x ∂D.μ := by
    intro n
    simpa [g] using mix_integral D.ma D.mb D.square D.ha D.hb D.identity ht n 0 0
  have m : Measurable (blend t D.a D.b) := by
    unfold blend
    exact (D.ma.const_mul _).add (D.mb.const_mul _)
  have e := poisson_integral hL m D.square (blend_bound ht D.ha D.hb)
  change L^2 * (∑' n, pmf L n * mix (delta (delta H)) n 0 0 t) = _
  simp_rw [E]
  unfold g
  rw [e.tsum_eq,← integral_const_mul,expPath]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  unfold expKernel exponent blend
  rw [show (1-t)*(L*(D.a x-1)) + t*(L*(D.b x-1)) =
    L*((1-t)*D.a x+t*D.b x-1) by ring]
  ring

def spectral (hL : 0 ≤ L) (h : Growth H) (D : Kernel H) : SpectralData (path L h) where
  Ω := D.Ω
  μ := D.μ
  u := exponent L D.a
  v := exponent L D.b
  hu := (D.ma.sub_const _).const_mul _
  hv := (D.mb.sub_const _).const_mul _
  hu0 := by
    filter_upwards [D.ha] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (abs_le.mp hx).2)
  hv0 := by
    filter_upwards [D.hb] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (abs_le.mp hx).2)
  square := by
    refine (D.square.const_mul (L^2)).congr (Eventually.of_forall fun x => ?_)
    unfold exponent
    ring
  rep := D.representation hL h

end Kernel
end Stationarity.PoissonMix
