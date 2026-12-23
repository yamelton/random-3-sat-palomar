module
public import Unified.InversionProofSynthesis
import all Unified.InversionProofSynthesis
@[expose] public section


/-! Separate the two one-dimensional inversions. At the pole remove
both the constant and the linear term in the frequency before integration,
so that no principal-value interpretation is needed. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Set Filter Signs AddClause
open scoped ComplexConjugate Topology


abbrev Point := ℕ × ℝ

def atom (s : ℂ) (a b : ℝ) := (a:ℂ)^s * conj ((b:ℂ)^s)

def base (a b : ℝ) (i : Point) := atom (exponentB i.1 i.2) a b

def residue (t a b : ℝ) : ℂ :=
  ↑(a*b) + ↑t * Complex.I * ↑(b*E a-a*E b)

def cancel (i : Point) (a b : ℝ) : ℂ :=
  if i.1 = 1 then residue i.2 a b else 0

def upper (a b : ℝ) (i : Point) := atom (exponentA i.1 i.2) a b - cancel i a b

def Reciprocal (ν : Measure Point) : Prop :=
  ∀ a b, a ∈ Ioc (0:ℝ) 1 → b ∈ Ioc (0:ℝ) 1 →
    Integrable (base a b) ν ∧ (∫ i, base a b i ∂ν) = ↑((mix a b)⁻¹)

def Numerator (μ : Measure Point) : Prop :=
  ∀ a b, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 →
    Integrable (upper a b) μ ∧ (∫ i, upper a b i ∂μ) = ↑(entropy a b)

def kernels (μ ν : Measure Point) [SFinite μ] [SFinite ν] : Spectrum where
  Ω := Point × Point
  μ := μ.prod ν
  α x := exponentA x.1.1 x.1.2
  β x := exponentB x.2.1 x.2.2
  ma := by unfold exponentA; fun_prop
  mb := by unfold exponentB; fun_prop
  band _ := band_all ..

def priorMode (j : Point) (x : Square) :=
  base (1-x.1) (1-x.2) j

def compensated (x : Point × Point) (z : Pair) : ℝ :=
  (upper (A z) (B z) x.1 * priorMode x.2 (pri z)).re

def pole (x : Point × Point) (z : Pair) : ℝ :=
  (cancel x.1 (A z) (B z) * priorMode x.2 (pri z)).re

theorem pole_null (x : Point × Point) : null (pole x) := by
  by_cases hx : x.1.1 = 1
  · let f := fun t => (priorMode x.2 t).re
    let g := fun t => x.1.2 * (priorMode x.2 t).im
    have e : pole x = fun z =>
        lin (fun _ => 0) (fun _ => 0) (fun _ => 0) f z +
        logPart (fun _ => 0) (fun _ => 0) (fun t => -g t) g z := by
      funext z
      simp [pole,cancel,hx,residue,lin,logPart,f,g,Complex.mul_re,Complex.mul_im]
      ring
    rw [e]
    exact (lin_null _ _ _ _).add (log_null _ _ _ _)
  · intro p q z
    simp [project,center,both,pole,cancel,hx]

variable (μ ν : Measure Point) [SFinite μ] [SFinite ν]

theorem wave_split (x : Point × Point) :
    (kernels μ ν).w x = fun z => compensated x z + pole x z := by
  funext z
  change wave (exponentA x.1.1 x.1.2) (exponentB x.2.1 x.2.2) z = _
  rw [compensated,upper,sub_mul,Complex.sub_re,pole,sub_add_cancel]
  simp only [wave,mode,atom,priorMode,base,A,B,pri,map_mul]
  congr 1
  ring

theorem remove_pole (p q : Square) (z : Pair) (x : Point × Point) :
    (kernels μ ν).scalar z p q x =
      project q (project p (compensated x)) z := by
  erw [← Spectrum.projected,wave_split,project_add p (compensated x) (pole x),
    project_add q (project p (compensated x)) (project p (pole x))]
  simp only [pole_null x p q z,add_zero]

omit [SFinite μ] [SFinite ν] in
theorem posterior_bounds (x : UnitI) : 1 - (x:ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr x.property.2,sub_le_self _ x.property.1⟩

theorem combined (hu : Numerator μ) (hb : Reciprocal ν) :
    Represents (μ.prod ν) compensated reduced := by
  intro z hz
  obtain ⟨hi,he⟩ := hu (A z) (B z) (posterior_bounds z.1.2) (posterior_bounds z.2.2)
  obtain ⟨hj,hf⟩ := hb (1-z.1.1) (1-z.2.1)
    ⟨sub_pos.mpr hz.1,(posterior_bounds z.1.1).2⟩
    ⟨sub_pos.mpr hz.2,(posterior_bounds z.2.1).2⟩
  have H := hi.mul_prod hj
  refine ⟨H.re,?_⟩
  refine (integral_re H).trans ?_
  rw [integral_prod_mul,he,hf,← Complex.ofReal_mul]
  change ((↑(entropy (A z) (B z) * (mix (1-z.1.1) (1-z.2.1))⁻¹) : ℂ)).re = _
  rw [Complex.ofReal_re,← div_eq_mul_inv]
  exact congrArg (entropy (A z) (B z) / ·) (mix_z (pri z))

theorem deterministic (hu : Numerator μ) (hb : Reciprocal ν) :
    (kernels μ ν).Deterministic := by
  intro z hz p q hp hq
  have h := ((((combined μ ν hu hb).centered p hp).centered q hq) z hz).2
  rw [← reduced_project,← h]
  change _ = ∫ x : Point × Point, (kernels μ ν).scalar z p q x ∂μ.prod ν
  simp_rw [remove_pole]

end Stationarity.PoissonMix.Inversion
