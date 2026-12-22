module
public import Unified.SpectralGrowth
import all Unified.SpectralGrowth
@[expose] public section


/-! A finite-count sufficient condition for the PoissonPath of §8 and
Appendix B. There is no interpolation derivative or infinite sum among
the interface fields. -/

open Set MeasureTheory Filter
noncomputable section
namespace Stationarity.PoissonMix
open Signs AddClause

/-- At fixed counts H i j averages the site entropy with i warnings
from Q and j from R. On an axis all signs are fair. For the first
difference a single signed insertion may be fixed on the first sign by
symmetry. The two-insertion transform must include both signs. -/
structure Counts (d : ℕ) (Q R : Law) where
  H : Table
  old : ∀ n, H n 0 = conditioned d Q site n
  fresh : ∀ n, H 0 n = conditioned d R site n
  left : ∀ n, delta H n 0 = conditioned d Q (added d Q R) n
  right : ∀ n, delta H 0 n = conditioned d R (added d Q R) n
  transform : Kernel H

variable {ρ : ProbabilityMeasure UnitI} {Q R : Law} {d : ℕ} {r : ℝ}

theorem left_mean {L : ℝ} {H : Table} {a : ℕ → ℝ} {v : ℝ}
    (e : ∀ n, H n 0 = a n) (h : HasSum (fun n => pmf L n * a n) v) :
    mean L H 0 = v := by
  simp only [mean,term,mix_left,zero_add,e]
  exact h.tsum_eq

theorem right_mean {L : ℝ} {H : Table} {a : ℕ → ℝ} {v : ℝ}
    (e : ∀ n, H 0 n = a n) (h : HasSum (fun n => pmf L n * a n) v) :
    mean L H 1 = v := by
  simp only [mean,term,mix_right,zero_add,e]
  exact h.tsum_eq

def Counts.toPath (hd : 1 ≤ d) (hr : 0 ≤ r) (F : PriorFixed ρ d r)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) (D : Counts d Q R) :
    PoissonPath d r Q R where
  C := path (r * (d+1:ℝ)) (kernel_growth D.transform (priorSurvival_of_admissible hQ F.below F.integrable) hQ.2 (priorSurvival_of_admissible hR F.below F.integrable) hR.2 D.old D.fresh)
  initial := left_mean D.old (site_mean
    (priorSurvival_of_admissible hQ F.below F.integrable) hQ.2 hr d)
  final := right_mean D.fresh (site_mean
    (priorSurvival_of_admissible hR F.below F.integrable) hR.2 hr d)
  left := congrArg (r * (d+1:ℝ) * ·)
    (left_mean D.left (signed_mean hd hr F hQ hQ hR))
  right := congrArg (r * (d+1:ℝ) * ·)
    (right_mean D.right (signed_mean hd hr F hR hQ hR))
  spectral := D.transform.spectral (by positivity) (kernel_growth D.transform (priorSurvival_of_admissible hQ F.below F.integrable) hQ.2 (priorSurvival_of_admissible hR F.below F.integrable) hR.2 D.old D.fresh)

def treeData (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (D : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, Counts d Q R) :
    TreeData ρ d r where
  selected := F
  degree := hd
  density := hr
  path Q hQ R hR := (D Q hQ R hR).toPath hd hr.le F hQ hR

theorem improvement (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (D : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, Counts d Q R)
    (hQ : Q ∈ admissible ρ) (hne : treeUpdate d r Q ≠ Q) :
    poissonScore d r Q < poissonScore d r (treeUpdate d r Q) :=
  (treeData hd hr F D).improvement hQ hne

theorem maximum (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (D : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, Counts d Q R) :
    ∃ Q ∈ admissible ρ, treeUpdate d r Q = Q ∧
      ∀ R ∈ admissible ρ, poissonScore d r R ≤ poissonScore d r Q :=
  (treeData hd hr F D).maximum

end Stationarity.PoissonMix
