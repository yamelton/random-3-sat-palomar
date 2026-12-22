module
public import ThreeSat.Reference.Geometry
import all ThreeSat.Reference.Geometry
public import ThreeSat.Extremum.Close
import all ThreeSat.Extremum.Close
@[expose] public section


/-! Identification of a finite rule by its full power sequence. This
also permits unbounded or discontinuous tests on the finite support. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability
open scoped ENNReal
noncomputable section

def point (D : ℤ) (p : Point) : Msg :=
  if h : (p.1:ℝ)/D ∈ Ico (0:ℝ) 1 then ⟨_,h⟩ else ⟨0,by norm_num⟩

def rawLaw (D : ℤ) : Rule → Measure Msg
  | [] => 0
  | p::L => ENNReal.ofReal p.2 • Measure.dirac (point D p) + rawLaw D L

def lawOf (D : ℤ) (L : Rule) :=
  ENNReal.ofReal ((mass L:ℝ)⁻¹) • rawLaw D L

def OnMsg (D : ℤ) (L : Rule) : Prop :=
  ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < D ∧ 0 ≤ p.2

variable {L : Rule} {D : ℤ}

theorem finite_raw (D : ℤ) (L : Rule) (f : Msg → ℝ) : Integrable f (rawLaw D L) := by
  induction L with
  | nil => simp [rawLaw]
  | cons p L ih =>
    rw [rawLaw]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

theorem raw_eq (hd : 0 < D) (hs : OnMsg D L) (f : ℝ → ℝ) :
    (∫ x : Msg, f x.val ∂rawLaw D L) = eval D L f := by
  induction L with
  | nil => simp [rawLaw]
  | cons p L ih =>
    obtain ⟨h₁,h₂,h₃⟩ := hs p (List.mem_cons_self ..)
    have hh : (0:ℝ) < D := by exact_mod_cast hd
    have hu : (p.1:ℝ)/D ∈ Ico (0:ℝ) 1 := ⟨div_nonneg (by exact_mod_cast h₁) hh.le,
      (div_lt_one hh).mpr (by exact_mod_cast h₂)⟩
    rw [rawLaw,integral_add_measure ((integrable_dirac (by simp)).smul_measure
        ENNReal.ofReal_ne_top) (finite_raw D L _),integral_smul_measure,
      integral_dirac,ih (fun _ hp => hs _ (List.mem_cons_of_mem p hp)),eval_cons]
    simp [point,hu,ENNReal.toReal_ofReal (show (0:ℝ) ≤ p.2 by exact_mod_cast h₃)]

theorem law_eq (hd : 0 < D) (hs : OnMsg D L) (hm : 0 < mass L) (f : ℝ → ℝ) :
    (∫ x : Msg, f x.val ∂lawOf D L) = average D L f := by
  have hh : (0:ℝ) < mass L := by exact_mod_cast hm
  rw [lawOf,integral_smul_measure,raw_eq hd hs,
    ENNReal.toReal_ofReal (inv_pos.mpr hh).le,smul_eq_mul,Propagation.average,div_eq_inv_mul]

theorem law_prob (hd : 0 < D) (hs : OnMsg D L) (hm : 0 < mass L) :
    IsProbabilityMeasure (lawOf D L) := by
  have hh : (0:ℝ) < mass L := by exact_mod_cast hm
  have hu := law_eq hd hs hm (fun _ => 1)
  rw [integral_const,smul_eq_mul,mul_one,Propagation.average,eval_one,div_self hh.ne',measureReal_def] at hu
  constructor
  have h : lawOf D L Set.univ ≠ ⊤ := fun he => by rw [he,ENNReal.toReal_top] at hu; norm_num at hu
  rw [← ENNReal.ofReal_toReal h,hu,ENNReal.ofReal_one]

theorem by_moments (hd : 0 < D) (hs : OnMsg D L) (hm : 0 < mass L)
    {μ : Measure Msg} [IsProbabilityMeasure μ]
    (he : ∀ i, moment μ i = average D L (·^i)) (f : ℝ → ℝ) :
    (∫ x : Msg, f x.val ∂μ) = average D L f := by
  haveI := law_prob hd hs hm
  have e : μ = lawOf D L :=
    Extremum.msg_ext (fun i => (he i).trans (law_eq hd hs hm (·^i)).symm)
  rw [e,law_eq hd hs hm]

end
end ThreeSat.Reference
