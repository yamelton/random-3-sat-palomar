module
public import Unified.QuotientFirstZero
import all Unified.QuotientFirstZero
@[expose] public section



noncomputable section
namespace Unified
open Filter Topology Quotient
variable {d : ℕ} {p r : ℝ}



structure ZeroSurvey (F : Site) (hd : 0 < d) (r : ℝ) (y : Literal) : Prop where
  positive : 0 < F.S (omega hd r y)
  fixed : F.a (omega hd r y) = y
  score : F.trial hd r y = 0

variable {F : Site} {hd : 0 < d} {y : Literal}

lemma product_zero (hr : 0 < r) (hs : 0 < F.S (omega hd r y)) (hz : F.trial hd r y = 0) :
    r = F.quotient d (omega hd r y) := by
  let M := F.model hd hr
  have he : M.relaxed (M.prod y) = 0 := (M.product_score y).trans hz
  exact (crossing hd hr hs ((M.regW (M.prod y)).B_nn d)).2.2.mp he



def CandidateValues (F : Site) (d : ℕ) :=
  {v : ℝ | ∃ u : Intensity, u.val ≠ 0 ∧ v = F.quotient d u}

end Unified
