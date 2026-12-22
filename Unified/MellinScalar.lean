module
public import Unified.MellinFubini
import all Unified.MellinFubini
@[expose] public section



noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause Function
open scoped ComplexConjugate
variable {Q R : Law} {d : ℕ} {ρ : ProbabilityMeasure UnitI} {r : ℝ} {α β : ℂ}

theorem wave_merge (α β : ℂ) (z u : Pair) : wave α β (merge z u) =
    ((mode α β z.1 * conj (mode α β z.2)) * (mode α β u.1 * conj (mode α β u.2))).re := by
  simp only [wave,merge,mode_glue,map_mul]
  congr 1
  ring

theorem both_wave (α β : ℂ) (z : Pair) (p : Square) :
    both p (wave α β) z = wave α β z * (mode α β p).re := by
  rw [both,wave_merge,wave_merge]
  simp only [both,wave_merge,mode_zero,map_one,mul_one,one_mul,wave,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

def coeff (α β : ℂ) (p : Square) := center (fun q => (mode α β q).re) p

theorem project_wave (α β : ℂ) (p : Square) :
    project p (wave α β) = fun z => wave α β z * coeff α β p := by
  funext z
  simp only [project,center,both_wave,coeff]
  ring

theorem project_mul (q : Square) (f : Pair → ℝ) (t : ℝ) :
    project q (fun z => f z * t) = fun z => project q f z * t := by
  funext z
  simp only [project,center,both]
  ring

namespace Spectrum
variable (S : Spectrum)

def amplitude (p : Square) (x : S.Ω) := coeff (S.α x) (S.β x) p
def scalar (z : Pair) (p q : Square) (x : S.Ω) :=
  S.w x z * S.amplitude q x * S.amplitude p x

theorem projected (z : Pair) (p q : Square) (x : S.Ω) :
    project q (project p (S.w x)) z = S.scalar z p q x := by
  rw [w,project_wave,project_mul,project_wave]
  rfl

attribute [local fun_prop] Complex.measurable_re

@[fun_prop] theorem amp_m : Measurable (uncurry S.amplitude) := by
  have ma := S.ma
  have mb := S.mb
  unfold uncurry amplitude coeff center mode
  fun_prop

theorem scalar_m (z : Pair) : Measurable (uncurry (uncurry (S.scalar z))) := by
  have m : Measurable (fun x : S.Ω => S.w x z) := by
    have H := S.wm.comp (show Measurable (fun x : S.Ω => (x,z)) by fun_prop)
    exact H
  have a : Measurable (fun t : (Square × Square) × S.Ω => S.amplitude t.1.1 t.2) := by
    have H := S.amp_m.comp (show Measurable
      (fun t : (Square × Square) × S.Ω => (t.1.1,t.2)) by fun_prop)
    exact H
  have b : Measurable (fun t : (Square × Square) × S.Ω => S.amplitude t.1.2 t.2) := by
    have H := S.amp_m.comp (show Measurable
      (fun t : (Square × Square) × S.Ω => (t.1.2,t.2)) by fun_prop)
    exact H
  exact ((m.comp measurable_snd).mul b).mul a

def ProjectedInversion : Prop := ∀ z, Safe z →
  ScalarIntegral S.μ (S.scalar z) (fun p q => project q (project p site) z)

theorem local_of_projected (F : PriorFixed ρ d r) (H : S.ProjectedInversion) :
    S.LocalInversion ρ d := by
  intro Q hQ R hR z hz
  have hp := priorSurvival_of_admissible hQ F.below F.integrable
  have hr := priorSurvival_of_admissible hR F.below F.integrable
  rw [two,double_project d hp hr hQ hR site_controlled,(H z hz).signed_exchange d hp hr]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only [w]
  rw [double_project d hp hr hQ hR (S.band x).controlled]
  simp only [← S.projected,w]

end Spectrum
end Stationarity.PoissonMix
