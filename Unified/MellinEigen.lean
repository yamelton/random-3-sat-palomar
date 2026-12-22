module
public import Unified.MellinMode
import all Unified.MellinMode
@[expose] public section


/-! The two sign choices act on conjugate modes. A sign-randomized
whole-clause insertion has a real eigenvalue, including posterior zeros. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause
open scoped ComplexConjugate
attribute [local fun_prop] Complex.measurable_re Complex.measurable_im
variable {α β : ℂ} {Q R : Law}

def wave (α β : ℂ) (z : Pair) : ℝ :=
  (mode α β z.1 * conj (mode α β z.2)).re

@[simp] theorem wave_zero (α β : ℂ) : wave α β 0 = 1 := by simp [wave]

theorem wave_sym (α β : ℂ) : Sym (wave α β) := by
  intro z
  simp [wave,Complex.mul_re]
  ring

theorem Band.wave_le (h : Band α β) (z : Pair) : |wave α β z| ≤ gauge z := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (h.envelope _) (h.envelope _) (norm_nonneg _) (W_pos _).le

theorem Band.controlled (h : Band α β) : Controlled (wave α β) := by
  refine ⟨?_,1,zero_le_one,fun z => by rw [one_mul]; exact h.wave_le z⟩
  unfold wave
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  fun_prop

theorem Band.wave_left (h : Band α β) (d : ℕ) (hp : PriorSurvival Q) (z : Pair) :
    addLeft d Q (wave α β) z = (mode α β z.1 *
      (∫ p, mode α β p ∂(warning d Q : Measure Square)) * conj (mode α β z.2)).re := by
  have hi : Integrable (mode α β) (warning d Q : Measure Square) :=
    h.integrable (hp.starClause Q (d-1))
  have he := integral_re ((hi.const_mul (mode α β z.1)).mul_const (conj (mode α β z.2)))
  rw [integral_mul_const,integral_const_mul] at he
  simp only [addLeft,wave,insert,mode_glue]
  exact he

theorem Band.eigen (h : Band α β) (d : ℕ) (hp : PriorSurvival Q) (z : Pair) :
    shift (kick d Q) (wave α β) z = factor d Q α β * wave α β z := by
  rw [sym_kick d hp h.controlled (wave_sym _ _),h.wave_left d hp,h.wave_left d hp]
  simp only [wave,factor,Prod.fst_swap,Prod.snd_swap,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem Band.double (h : Band α β) (d : ℕ) (hp : PriorSurvival Q)
    (hr : PriorSurvival R) (z : Pair) :
    diff (kick d Q) (kick d R) (diff (kick d Q) (kick d R) (wave α β)) z =
      wave α β z * (factor d R α β - factor d Q α β)^2 := by
  have e : diff (kick d Q) (kick d R) (wave α β) =
      fun w => wave α β w * (factor d R α β - factor d Q α β) := by
    funext w
    rw [diff,h.eigen d hp,h.eigen d hr]
    ring
  rw [e,diff,shift,shift,integral_mul_const,integral_mul_const,← shift,← shift,
    h.eigen d hr,h.eigen d hp]
  ring

structure Spectrum where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [sf : SFinite μ]
  α : Ω → ℂ
  β : Ω → ℂ
  ma : Measurable α
  mb : Measurable β
  band : ∀ x, Band (α x) (β x)

attribute [instance] Spectrum.meas Spectrum.sf

namespace Spectrum
variable (S : Spectrum)

def w (x : S.Ω) := wave (S.α x) (S.β x)
def value (d : ℕ) (Q : Law) (x : S.Ω) := factor d Q (S.α x) (S.β x)

@[fun_prop] theorem wm : Measurable (Function.uncurry S.w) := by
  have ma := S.ma
  have mb := S.mb
  unfold Function.uncurry w wave mode
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  fun_prop

@[fun_prop] theorem vm (d : ℕ) (Q : Law) : Measurable (S.value d Q) := by
  have ma := S.ma
  have mb := S.mb
  have mm : Measurable (fun t : S.Ω × Square => mode (S.α t.1) (S.β t.1) t.2) := by
    unfold mode
    fun_prop
  exact Complex.measurable_re.comp
    (mm.stronglyMeasurable.integral_prod_right' (ν:=(warning d Q : Measure Square))).measurable

end Spectrum
end Stationarity.PoissonMix
