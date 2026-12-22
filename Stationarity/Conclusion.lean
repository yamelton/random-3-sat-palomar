module
public import Stationarity.FirstVariation
import all Stationarity.FirstVariation
@[expose] public section


/-! Remaining analytic interface and main theorems for the actual Poisson
score and the weighted update. No free update function remains here. -/

open MeasureTheory
noncomputable section
namespace Stationarity

/-- Derivatives on the segment of *clause* laws. The endpoint slopes
are written as raw mean insertion differences, before cancellation. -/
structure PoissonPath (d : ℕ) (r : ℝ) (Q R : Law) where
  C : Curve
  initial : C.value 0 = poissonSite d r Q
  final : C.value 1 = poissonSite d r R
  left : C.slope 0 = r*(d+1:ℝ)*AddClause.signedCost d r Q Q R
  right : C.slope 1 = r*(d+1:ℝ)*AddClause.signedCost d r R Q R
  spectral : SpectralData C

structure TreeData (ρ : ProbabilityMeasure UnitI) (d : ℕ) (r : ℝ) where
  selected : PriorFixed ρ d r
  degree : 1 ≤ d
  density : 0 < r
  path : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, PoissonPath d r Q R

variable {ρ : ProbabilityMeasure UnitI} {d : ℕ} {r : ℝ}
namespace TreeData

def model (B : TreeData ρ d r) : SiteModel ρ d r (poissonSite d r) (treeUpdate d r) where
  degree := B.degree
  density := B.density
  below := B.selected.below
  integrable := B.selected.integrable
  preserves _ h := B.selected.preserves h
  path Q hQ R hR :=
    let P := B.path Q hQ R hR
    { C := P.C
      initial := P.initial
      final := P.final
      left := by rw [P.left, AddClause.signedCost_eq B.degree B.selected hQ hQ hR]
      right := by rw [P.right, AddClause.signedCost_eq B.degree B.selected hR hQ hR]
      spectral := P.spectral }

theorem improvement (B : TreeData ρ d r) {Q : Law} (hQ : Q ∈ admissible ρ)
    (hne : treeUpdate d r Q ≠ Q) :
    poissonScore d r Q < poissonScore d r (treeUpdate d r Q) :=
  B.model.update_strict hQ hne

theorem maximum (B : TreeData ρ d r) :
    ∃ Q ∈ admissible ρ, treeUpdate d r Q = Q ∧
      ∀ R ∈ admissible ρ, poissonScore d r R ≤ poissonScore d r Q :=
  B.model.maximum

theorem silent_path (B : TreeData ρ 2 r) {Q : Law}
    (hQ : Q ∈ admissible ρ) (ht : treeUpdate 2 r Q = Q) :
    ∃ P : Comparison 2 r momentWeight (moment (silent ρ)) (moment Q)
        (moment (silent ρ)) (poissonScore 2 r Q),
      Nonempty (SpectralData P.site) ∧ FinalSlope P := by
  obtain ⟨P,he,hf⟩ := B.model.anchored_comparison (silent_admissible ρ) hQ
    B.selected.silent_fixed ht (poisson_endpoints ρ 2 r).1
  refine ⟨P,?_,?_⟩
  · rw [he]
    exact ⟨(B.model.path _ (silent_admissible ρ) _ hQ).spectral⟩
  · unfold FinalSlope
    norm_num at hf
    exact hf

/-- Conditional sign and both equality cases, specialized to three literals. -/
theorem information (B : TreeData ρ 2 r) (hz : AtCrossing ρ (poissonRow 2 r) 2 r)
    (H : Law → ℝ) (Ha lo hi : ℝ)
    (polar : ∀ Q ∈ admissible ρ, treeUpdate 2 r Q = Q → H Q < lo →
      Nonempty (PolarCase ρ Q r (poissonScore 2 r Q)))
    (interior : ∀ Q ∈ admissible ρ, treeUpdate 2 r Q = Q → lo ≤ H Q → H Q ≤ hi →
      poissonScore 2 r Q < 0)
    (small : ∀ Q ∈ admissible ρ, treeUpdate 2 r Q = Q → hi < H Q →
      Nonempty (SmallCase ρ Q r (poissonScore 2 r Q) (Ha-H Q))) :
    ∀ Q ∈ admissible ρ, poissonScore 2 r Q ≤ 0 ∧
      (poissonScore 2 r Q = 0 ↔ RevealsNothing Q ∨ RevealsBit Q) :=
  poisson_information B.model hz H Ha lo hi polar interior small

end TreeData
end Stationarity
