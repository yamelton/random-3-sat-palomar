module
public import Unified.InversionProofAffine
import all Unified.InversionProofAffine
@[expose] public section


/-! A representation only has to hold at backgrounds with positive prior
survivals. Signed insertions preserve this domain. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Set Filter Signs AddClause
open scoped ComplexConjugate Topology


def mix (a b : ℝ) : ℝ := a+b-a*b

def entropy (a b : ℝ) : ℝ :=
  E (mix a b) - E a - E b + (1+Real.log 2)*a*b + (b*E a + a*E b)/2

def reduced (z : Pair) : ℝ := entropy (A z) (B z) / Z (pri z)

theorem mix_z (x : Square) : mix (1-(x.1:ℝ)) (1-(x.2:ℝ)) = Z x := by
  unfold mix Z; ring

theorem reduced_eq (z : Pair) :
    reduced z = site z +
     (lin (fun x => Real.log (Z x)) (fun _ => 0) (fun _ => 0)
          (fun x => (1+Real.log 2)/Z x) z +
      logPart (fun x => -1/Z x) (fun x => -1/Z x)
        (fun x => 1/2/Z x) (fun x => 1/2/Z x) z) := by
  have he : mix (A z) (B z) = Z (post z) := mix_z (post z)
  simp only [reduced,entropy,he,E,lin,logPart,site,bracket]
  ring

theorem reduced_project (p q : Square) (z : Pair) :
    project q (project p reduced) z = project q (project p site) z := by
  rw [funext reduced_eq,project_add,project_add]
  apply add_eq_left.mpr
  apply null.add
  · apply lin_null
  · apply log_null

def Represents {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Pair → ℝ) (g : Pair → ℝ) :=
  ∀ z, Safe z →
    Integrable (fun x => F x z) μ ∧ (∫ x, F x z ∂μ) = g z

namespace Represents
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω → Pair → ℝ} {g : Pair → ℝ}

theorem insert (h : Represents μ F g) (p : Square) (hp : (p.1:ℝ) < 1) :
    Represents μ (fun x => both p (F x)) (both p g) := by
  intro z hz
  have hl : Safe (p,0) := ⟨hp,by simp⟩
  have hr : Safe (0,p) := ⟨by simp,hp⟩
  obtain ⟨hi,he⟩ := h _ (hl.merge hz)
  obtain ⟨hi',he'⟩ := h _ (hr.merge hz)
  refine ⟨(hi.add hi').const_mul _,?_⟩
  simp only [both, integral_const_mul, integral_add hi hi',he,he']

theorem subtract (h : Represents μ F g) {H : Ω → Pair → ℝ} {k : Pair → ℝ}
    (j : Represents μ H k) :
    Represents μ (fun x z => F x z - H x z) (fun z => g z - k z) := by
  intro z hz
  obtain ⟨hi,he⟩ := h z hz
  obtain ⟨hi',he'⟩ := j z hz
  exact ⟨hi.sub hi',by rw [integral_sub hi hi',he,he']⟩

theorem plus (h : Represents μ F g) {H : Ω → Pair → ℝ} {k : Pair → ℝ}
    (j : Represents μ H k) :
    Represents μ (fun x z => F x z + H x z) (fun z => g z + k z) := by
  intro z hz
  obtain ⟨hi,he⟩ := h z hz
  obtain ⟨hi',he'⟩ := j z hz
  exact ⟨hi.add hi',by rw [integral_add hi hi',he,he']⟩

theorem scale (h : Represents μ F g) (r : ℝ) :
    Represents μ (fun x z => r * F x z) (fun z => r * g z) := by
  intro z hz
  obtain ⟨hi,he⟩ := h z hz
  exact ⟨hi.const_mul r,by rw [integral_const_mul,he]⟩

theorem centered (h : Represents μ F g) (p : Square) (hp : (p.1:ℝ) < 1) :
    Represents μ (fun x => project p (F x)) (project p g) :=
  (h.insert p hp).subtract ((h.insert (p.1,0) hp).plus
    (((h.insert (p.1,1) hp).subtract (h.insert (p.1,0) hp)).scale p.2))

end Represents

end Stationarity.PoissonMix.Inversion
