module
public import ThreeSat.Weak.Moments
import all ThreeSat.Weak.Moments
@[expose] public section


/-! Compact squares and intervals. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak

variable {Ω ι : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [T2Space Ω] [BorelSpace Ω]


theorem Tests.converge [HasOuterApproxClosed Ω] [FirstCountableTopology (ProbabilityMeasure Ω)]
    (D : Tests Ω ι) {P : ℕ → Law Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : ∀ i, Tendsto (fun n => (P n).E (D.funs i)) atTop (𝓝 (∫ x, D.funs i x ∂μ)))
    {f : Ω → ℝ} (hf : Continuous f) :
    Tendsto (fun n => (P n).E f) atTop (𝓝 (∫ x, f x ∂μ)) := by
  by_contra ht
  rw [tendsto_def] at ht
  push Not at ht
  obtain ⟨s,hs,hh⟩ := ht
  obtain ⟨m,hm,hu⟩ := extraction_of_frequently_atTop (show ∃ᶠ n in atTop, (P n).E f ∉ s from by simpa [frequently_atTop] using hh)
  obtain ⟨ν,l,hl,hν⟩ := compact (fun n => P (m n))
  have he : (ν : Measure Ω) = μ :=
    D.ext fun i => tendsto_nhds_unique (hν (D.funs i) (D.cont i))
      ((h i).comp (hm.tendsto_atTop.comp hl.tendsto_atTop))
  rw [← he] at hs
  obtain ⟨n,hn⟩ := ((hν f hf).eventually hs).exists
  exact hu (l n) hn

abbrev UnitInterval := Set.Icc (0:ℝ) 1
abbrev Square := UnitInterval × UnitInterval

def powers : Tests UnitInterval ℕ where
  funs i x := x.val ^ i
  cont _ := by fun_prop
  one := ⟨0,fun _ => pow_zero _⟩
  mult i j := ⟨i+j,fun _ => pow_add _ _ _⟩
  separates x y h := ⟨1,by simpa using mt Subtype.ext h⟩

def mixed : Tests Square (ℕ × ℕ) where
  funs i x := x.1.val ^ i.1 * x.2.val ^ i.2
  cont _ := by fun_prop
  one := ⟨(0,0),by simp⟩
  mult i j := ⟨(i.1+j.1,i.2+j.2),by intro x; simp only [pow_add]; ring⟩
  separates x y h := by
    by_cases he : x.1 = y.1
    · exact ⟨(0,1),by simpa using mt Subtype.ext (fun hs => h (Prod.ext he hs))⟩
    exact ⟨(1,0),by simpa using mt Subtype.ext he⟩

end ThreeSat.Weak
