module
public import ThreeSat.Mesh.Density
import all ThreeSat.Mesh.Density
@[expose] public section


/-! A quadrature estimate for arbitrary analytic tests. The same
statement is useful for changing a single frequency in a tensor product. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mesh

theorem Growth.bound {f : ℂ → ℂ} {d M : ℝ} (h : ∀ z ∈ strip d, ‖f z‖ ≤ M) :
    Growth d f :=
  ⟨0,|M|,abs_nonneg _,fun z hz => by simpa using (h z hz).trans (le_abs_self M)⟩

def toll (d D : ℝ) := 24 * drop (D*d)

structure Rule (D : ℝ) (f : ℝ → ℝ) (e : ℝ) : Prop where
  ints : Integrable f
  sums : Summable (fun n => f (abscissa D n) / D)
  close : |mesh D f - ∫ x, f x| ≤ e

variable {f : ℂ → ℂ} {g : ℝ → ℝ} {d D : ℝ} {n : ℕ}

set_option maxHeartbeats 600000 in
theorem close_rule_ae (hd : 0 < d) (hu : d ≤ 9/20) (hD : 0 < D)
    (hf : DifferentiableOn ℂ f (strip d)) (hg : Growth d f)
    (he : ∀ x : ℝ, x ≠ 0 → kernel n x*f x = g x) {B : ℝ → ℝ}
    (hi : Integrable (fun x => density n x*B x))
    (hb : ∀ u : ℝ, |u| = d → ∀ x : ℝ, x ≠ 0 → ‖f (line u x)‖ ≤ B x) :
    Rule D g (toll d D * ∫ x, density n x*B x) := by
  let F (z : ℂ) := kernel n z * f z
  have hh : Regular d F := kernel_regular hu n hf hg
  have hc : ∀ x : ℝ, F x = ((F x).re:ℂ) := by
    have hz : ∀ᶠ x : ℝ in 𝓝[≠] (0:ℝ), F x = ((F x).re:ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [show F x = (g x:ℂ) from he _ hx,Complex.ofReal_re]
    intro x
    by_cases h : x = 0
    · subst x
      have hh' : Continuous (fun x : ℝ => F x) := hh.continuous hd
      exact tendsto_nhds_unique_of_eventuallyEq hh'.continuousWithinAt
        ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp hh')).continuousWithinAt) hz
    rw [show F x = (g x:ℂ) from he _ h,Complex.ofReal_re]
  have h₀ : Integrable (fun x : ℝ => F x)  := by
    simpa using hh.ints (show |(0:ℝ)| ≤ d by simpa using hd.le)
  have he' : (fun x : ℝ => (F x).re) =ᵐ[volume] g := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
    rw [show F x = (g x:ℂ) from he _ hx,Complex.ofReal_re]
  have hs (m : ℤ) : (F (abscissa D m)).re = g (abscissa D m) := by
    have hx : abscissa D m ≠ 0 := by
      apply div_ne_zero _ hD.ne'
      rcases lt_or_ge m 0 with h|h
      · have : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        linarith
      · have : 0 ≤ (m:ℝ) := by exact_mod_cast h
        linarith
    rw [show F (abscissa D m) = (g (abscissa D m):ℂ) from he _ hx,Complex.ofReal_re]
  obtain ⟨i,k⟩ := hh.apply hd hD hc
  simp only [mesh,hs,integral_congr_ae he'] at i k
  refine ⟨h₀.re.congr he',i,k.trans ?_⟩
  have hu' (u : ℝ) (h : |u| = d) : edge F u ≤ 12*(∫ x, density n x*B x) := by
    rw [edge,← integral_const_mul]
    apply integral_mono_ae (hh.ints h.le).norm (hi.const_mul _)
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hn
    have hx := kernel_bound hu n (line_mem h.le x)
    rw [line_re] at hx
    unfold F
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul hx (hb _ h _ hn) (norm_nonneg _) (mul_nonneg (by norm_num) (density_nn _ _))
  have hd' : 0 ≤ drop (D*d) := by
    unfold drop
    have : 0 < 1 - exp (-2*π*(D*d)) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (by rw [neg_mul,neg_mul]; exact neg_neg_of_pos (by positivity)))
    positivity
  rw [toll,mul_right_comm,mul_comm _ (drop _)]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [hu' (-d) (by simp [abs_of_pos hd]),hu' d (abs_of_pos hd)]) hd'

theorem close_rule (hd : 0 < d) (hu : d ≤ 9/20) (hD : 0 < D)
    (hf : DifferentiableOn ℂ f (strip d)) (hg : Growth d f)
    (he : ∀ x : ℝ, x ≠ 0 → kernel n x*f x = g x) {B : ℝ → ℝ}
    (hi : Integrable (fun x => density n x*B x))
    (hb : ∀ u : ℝ, |u| = d → ∀ x : ℝ, ‖f (line u x)‖ ≤ B x) :
    Rule D g (toll d D * ∫ x, density n x*B x) :=
  close_rule_ae hd hu hD hf hg he hi (fun u hu x _ => hb u hu x)

end ThreeSat.Mesh
