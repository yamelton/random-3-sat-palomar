module
public import Joint.Actual
import all Joint.Actual
@[expose] public section


/-! Transfer the sharper selected-zero bound through the exact threshold
identification to the variational quotient in the published coordinates. -/
namespace TrackKThree
open Random3SAT
set_option Elab.async false

theorem sharp_of_paper (H : Paper) :
    |Published.alpha - 426678429402444381061/10^20| ≤ 325/10^23 :=
  H.1.2.2 _ (Published.theorem_of_joint (Joint.of_paper H).1).2.1

theorem interval_of_paper (H : Paper) :
    Published.alpha ∈ Set.Icc (4.26678429402444381060675 : ℝ) 4.26678429402444381061325 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (sharp_of_paper H)
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

#print axioms sharp_of_paper
#print axioms interval_of_paper
end TrackKThree
