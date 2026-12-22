module
public import Criterion.General
import all Criterion.General
public import Direct.Bridge
import all Direct.Bridge
public import Direct.Integrability
import all Direct.Integrability
public import ThreeSat.Stability.Normalize
import all ThreeSat.Stability.Normalize
@[expose] public section


/-! Translate the qualitative stability inequalities into the two
contractions used by the planting proof. -/
open MeasureTheory Set
noncomputable section

namespace Random3SAT

variable {r : ℝ} {ν : Survey}

theorem Stability.general (hs : Stability r ν) : GeneralStability r ν := by
  refine ⟨hs.1,h,1,2,99/100,one_pos,by norm_num,by norm_num,?_,hs.2⟩
  intro t ht
  rw [one_mul]
  have hw := ThreeSat.Stability.h_compare ht
  exact ⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_right
    (by norm_num [ThreeSat.Stability.γ]) (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le)))⟩

theorem Hypotheses.general (h : Hypotheses r ν) : GeneralHypotheses r ν :=
  let ⟨a,b,c,d,e,f,g⟩ := h
  ⟨a,b,c,d,e,f.general,g⟩

namespace Direct

theorem flexible (hr : 0 ≤ r) {A : ThreeSat.Stability.Data}
    (hν : A.ν = (ν : Measure Message)) (hμ : A.μ = signs ν (rate r))
    (hs : GeneralStability r ν) : ThreeSat.Stability.Flexible A (rate r) := by
  have he : A.joint = branches r ν := by
    rw [ThreeSat.Stability.Data.joint,ThreeSat.Stability.Data.law,hν,hμ,branches,sides_eq]
  obtain ⟨hm,φ,l,u,b,hl,hu,hb,hc,hw⟩ := hs
  constructor
  · rw [hν]
    rw [← mean_eq ν] at hm
    exact hm
  refine ThreeSat.Stability.normalize (f:=φ) hl hu hb hc ?_ ?_
  · intro t ht
    rw [he,rate_eq hr,show 2*(3*r/2)=3*r by ring]
    exact ⟨(hw t ht).1,(hw t ht).2.1⟩
  intro t ht
  rw [he,rate_eq hr,show 2*(3*r/2)=3*r by ring]
  exact (hw t ht).2.2

end Direct
end Random3SAT
