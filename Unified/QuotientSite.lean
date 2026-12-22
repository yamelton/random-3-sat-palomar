module
public import Unified.QuotientProduct
import all Unified.QuotientProduct
@[expose] public section



noncomputable section
namespace Unified.Quotient
open Set Filter Topology MeasureTheory
open scoped unitInterval

private lemma finite_scale (μ : Intensity) (a : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal a • μ.val) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- Only evaluated on [0,1] in the mixture identity. -/
def segment (u v : Intensity) (t : ℝ) : Intensity :=
  ⟨ENNReal.ofReal (1-t) • u.val + ENNReal.ofReal t • v.val, by
    haveI hu := finite_scale u (1-t)
    haveI hv := finite_scale v t
    refine ⟨inferInstance, ae_add_measure_iff.mpr ⟨?_, ?_⟩,
      ae_add_measure_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Measure.ae_smul_measure u.property.2.1 _
    · exact Measure.ae_smul_measure v.property.2.1 _
    · exact Measure.ae_smul_measure u.property.2.2.1 _
    · exact Measure.ae_smul_measure v.property.2.2.1 _
    · exact (u.property.2.2.2.smul_measure ENNReal.ofReal_ne_top).add_measure
        (v.property.2.2.2.smul_measure ENNReal.ofReal_ne_top)⟩

theorem segment_moments (u v : Intensity) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Mix (moments u.val) (moments v.val) (moments (segment u v t).val) t := by
  intro n
  have hp (w : Intensity) : Integrable (fun x : I => (x : ℝ)^(n+1)) w.val :=
    (continuous_subtype_val.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold moments segment
  dsimp only
  rw [integral_add_measure ((hp u).smul_measure ENNReal.ofReal_ne_top)
    ((hp v).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
    ENNReal.toReal_ofReal ht.1, smul_eq_mul, smul_eq_mul]

/-- Every input is included in the domain, including the zero measure and δ₀. -/
structure Site where
  S : Intensity → ℝ
  a : Intensity → Literal
  tangent : ∀ u v : Intensity, S u + 2 * (∑' n,
    Dterm (moments u.val) (moments v.val) (moments (a u).val) n) ≤ S v

namespace Site
variable {d : ℕ} {r : ℝ} (F : Site)

def model (hd : 0 < d) (hr : 0 < r) : Model d r Intensity Literal where
  hd := hd
  hr := hr
  W u := moments u.val
  X y := moments y.val
  site := F.S
  output := F.a
  prod := omega hd r
  regW u := moments_regular u.property.2.2.1 u.property.2.2.2
  regX y := moments_regular y.property.2.1 y.property.2.2
  product := omega_moments hd hr
  determinate := fun {u v} h => Subtype.ext (moments_determinate u.property.2.1 v.property.2.1 h)
  tangent u := F.tangent u _

def quotient (d : ℕ) (u : Intensity) := ratio d (F.S u) (B d (moments u.val))
def trial (hd : 0 < d) (r : ℝ) (y : Literal) :=
  Gamma d r (F.S (omega hd r y)) (moments y.val)

theorem exact_sup (hd : 0 < d) (hr : 0 < r) :
    (⨆ u : Intensity, (G d r (F.S u) (moments u.val) : EReal)) =
    ⨆ y : Literal, (F.trial hd r y : EReal) :=
  (F.model hd hr).exact_sup

/-- Under the site tangent, global optimality implies the SP law and zero trial score. -/
theorem minimizing (hd : 0 < d) (hr : 0 < r) (u : Intensity) (hs : 0 < F.S u)
    (he : r = F.quotient d u)
    (hmin : ∀ v, 0 < F.S v → F.quotient d u ≤ F.quotient d v) :
    u = omega hd r (F.a u) ∧ F.a (omega hd r (F.a u)) = F.a u ∧
    F.trial hd r (F.a u) = 0 :=
  (F.model hd hr).minimizing hs he hmin

/-- A local minimum on just the segment to the product gives the same conclusion. -/
theorem local_minimizing (hd : 0 < d) (hr : 0 < r) (u : Intensity) (hs : 0 < F.S u)
    (he : r = F.quotient d u)
    (hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), let v := segment u (omega hd r (F.a u)) t
      0 < F.S v → F.quotient d u ≤ F.quotient d v) :
    u = omega hd r (F.a u) ∧ F.a (omega hd r (F.a u)) = F.a u ∧
    F.trial hd r (F.a u) = 0 :=
  (F.model hd hr).local_minimizing hs he (segment u (omega hd r (F.a u)))
    (fun _ ht => segment_moments _ _ ⟨ht.1.le, ht.2.le⟩)
    (fun _ _ => F.tangent u _) hmin

end Site
end Unified.Quotient
