module
public import Stationarity.Clause
import all Stationarity.Clause
public import Stationarity.Information
import all Stationarity.Information
@[expose] public section


/-!
Input-output interface to the variable calculation. The clause functional
is defined by an independent product of genuine laws. The site curvature
and one-insertion identity are inputs, not replacements for the desired
score inequality. Both endpoints of the derivative are kept explicit.
-/

open MeasureTheory Set
noncomputable section
namespace Stationarity

def scoreOf (d : ℕ) (r : ℝ) (site : Law → ℝ) (Q : Law) :=
  site Q - r*d*clauseCost d Q Q

structure SiteSegment (d : ℕ) (r : ℝ) (site : Law → ℝ) (T : Law → Law)
    (Q R : Law) where
  C : Curve
  initial : C.value 0 = site Q
  final : C.value 1 = site R
  left : C.slope 0 = r*(d+1:ℝ)*(clauseCost d (T Q) R - clauseCost d (T Q) Q)
  right : C.slope 1 = r*(d+1:ℝ)*(clauseCost d (T R) R - clauseCost d (T R) Q)
  spectral : SpectralData C

variable {ρ : ProbabilityMeasure UnitI} {d : ℕ} {r : ℝ}
    {site : Law → ℝ} {T : Law → Law} {Q R : Law}

structure SiteModel (ρ : ProbabilityMeasure UnitI) (d : ℕ) (r : ℝ)
    (site : Law → ℝ) (T : Law → Law) where
  degree : 1 ≤ d
  density : 0 < r
  below : ∀ᵐ x : UnitI ∂(ρ : Measure UnitI), (x:ℝ) < 1
  integrable : Integrable (fun x : UnitI => (1-(x:ℝ))⁻¹) (ρ : Measure UnitI)
  preserves : ∀ Q ∈ admissible ρ, T Q ∈ admissible ρ
  path : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, SiteSegment d r site T Q R

namespace SiteModel
variable (M : SiteModel ρ d r site T)

def comparison (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) :
    Comparison d r momentWeight (moment Q) (moment R) (moment (T Q))
      (scoreOf d r site R - scoreOf d r site Q) where
  site := (M.path Q hQ R hR).C
  initial := by
    rw [(M.path Q hQ R hR).left]
    exact insertion_series hQ hR (M.preserves Q hQ) M.below M.integrable d r
  clause := by
    have e : (M.path Q hQ R hR).C.value 1 - (M.path Q hQ R hR).C.value 0 -
        (scoreOf d r site R - scoreOf d r site Q) =
        r*d*(clauseCost d R R - clauseCost d Q Q) := by
      rw [(M.path Q hQ R hR).initial,(M.path Q hQ R hR).final]
      unfold scoreOf
      ring
    rw [e]
    exact clause_change_series hQ hR M.below M.integrable d r

def experiment : Experiment ρ d r (scoreOf d r site) T where
  hd := M.degree
  hr := M.density
  below := M.below
  integrable := M.integrable
  preserves := M.preserves
  segments Q hQ R hR := ⟨⟨M.comparison hQ hR,(M.path Q hQ R hR).spectral⟩⟩

include M in
theorem update_strict (hQ : Q ∈ admissible ρ) (hne : T Q ≠ Q) :
    scoreOf d r site Q < scoreOf d r site (T Q) :=
  M.experiment.full_update hQ hne

include M in
theorem maximum :
    ∃ Q ∈ admissible ρ, T Q = Q ∧
      ∀ R ∈ admissible ρ, scoreOf d r site R ≤ scoreOf d r site Q :=
  M.experiment.maximum_attained

/-- At stationary endpoints the two derivative expansions needed in
the small-information proof use exactly the same tilted pair law. -/
theorem anchored_comparison (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ)
    (htQ : T Q = Q) (htR : T R = R) (hz : scoreOf d r site Q = 0) :
    ∃ P : Comparison d r momentWeight (moment Q) (moment R) (moment Q)
        (scoreOf d r site R),
      P.site = (M.path Q hQ R hR).C ∧
      HasSum (fun i => r*(d+1:ℝ)*(momentWeight i*moment R i*(moment R i^d-moment Q i^d)))
        (P.site.slope 1) := by
  let S := M.path Q hQ R hR
  have h₀ : HasSum (fun i => r*(d+1:ℝ)*(momentWeight i*moment Q i*(moment R i^d-moment Q i^d)))
      (S.C.slope 0) := by
    rw [S.left,htQ]
    exact insertion_series hQ hR hQ M.below M.integrable d r
  have h₁ := (M.comparison hQ hR).clause
  change HasSum _ (S.C.value 1 - S.C.value 0 - (scoreOf d r site R - scoreOf d r site Q)) at h₁
  rw [hz,sub_zero] at h₁
  refine ⟨⟨S.C,h₀,h₁⟩,rfl,?_⟩
  change HasSum _ (S.C.slope 1)
  rw [S.right,htR]
  exact insertion_series hQ hR hR M.below M.integrable d r

end SiteModel
end Stationarity

