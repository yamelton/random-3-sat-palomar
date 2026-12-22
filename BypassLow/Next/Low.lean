module
public import MeasurePort
public import BypassLow.Next.Height
import all BypassLow.Next.Height
public import BypassLow.Next.Chord
import all BypassLow.Next.Chord
public import BypassLow.Next.Form
import all BypassLow.Next.Form
public import Gap.Base
import all Gap.Base
@[expose] public section


/-! Transfer the new blend through the Mellin integral and use the original
rate slack to get a uniform quantitative estimate, including H = 13/1000. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace BypassNext
open ThreeSat.Tree (Process)
open ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin ThreeSat.Polarized

open ThreeSat.Gap

def blend (E : Experiment) (r : ℝ≥0) (t : Rear) :=
  (338*exp (level E r unit t)+171*exp (level E r unit (erase t)))/480

section
variable {E : Experiment} {P : Process} {r : ℝ≥0}
    (h : E.Calibrated) (hp : (E.sign r).prior = P.data.μ.map lack)
include h hp

theorem blend_mean (F : Frame) :
    Mean F.law (fun z => blend E r z.2 * raw E z) (∫ p, fullValue E p ∂P.data.law) := by
  letI : IsProbabilityMeasure (P.data.law.map balance) :=
    Measure.isProbabilityMeasure_map bal_m.aemeasurable
  have hh := averaged F E (expect_phase h hp)
  have hb := averaged F E (expect_balanced h hp)
  refine (((hh.scale 338).add (hb.scale 171)).div 480).congr
    (fun z => by unfold blend; ring) ?_
  have hi := full_int E (P.data.law.map balance)
  have hm := hi.aestronglyMeasurable
  rw [integrable_map_measure hm bal_m.aemeasurable] at hi
  rw [integral_map bal_m.aemeasurable hm]
  exact ((((Mean.of_int (full_int E P.data.law)).scale 338).add
    ((Mean.of_int hi).scale 171)).div 480).eq.symm
end

variable {E : Experiment} {r : ℝ≥0}

theorem pointwise (hr : 2*(r:ℝ) ≤ β) (hh : height E ≤ 133/10000) (z : Node) :
    charge E r z ≤ (r:ℝ)^2*(blend E r z.2 * raw E z) := by
  refine (BypassNext.chord _ _).trans ?_
  have he := soft_cap hr hh z.1 z.2
  have hd : level E r z.1 z.2-level E r unit z.2 = 2*(r:ℝ)*linear E z := by
    simp only [level,linear,osc,Complex.sub_re]; ring
  rw [hd]
  have hw := mul_le_mul_of_nonneg_left he (sq_nonneg (2*(r:ℝ)*linear E z))
  unfold raw blend
  linarith only [hw]

/-- The selected process will supply the rate and cost bounds. Keeping them
separate here makes this implication independent of its numerical construction. -/
theorem low013_of_schur {P : Process} [P.data.Bounds] {a : ℝ} (F : Frame)
    (hc : SchurCheck P)
    (hr : 2*(P.rate:ℝ) ≤ (1-1/30000)*β)
    (hl : 63/10 ≤ (P.rate:ℝ)) (he : (P.rate:ℝ) = 3*a/2)
    (hiw : Coordinate.inv E.warning ≤ 142/100)
    (hk₀ : E.hidden ^ 2 ≤ 15*E.cost)
    (hp : E.prior = P.data.ν) (h : E.Calibrated)
    (hle : Coordinate.H E.warning ≤ 13/1000) :
    E.difference P.rate a ≤ -(8/10^6)*distance E^2 := by
  have upper_rate : 2*(P.rate:ℝ) ≤ β := hr.trans (by linarith only [β_pos])
  have hh : height E.warning ≤ 133/10000 := by
    refine (height_le (E:=E.warning) (h.power 1)).trans ?_
    linarith only [hle,warning_mass hp hiw]
  have hd := blend_mean (E:=E.warning) (h.power 1) (Experiment.field_prior hp) F
  have hu := (site_mean F E.warning P.rate).mono
    (hd.scale ((P.rate:ℝ)^2)) (pointwise upper_rate hh)
  have hn := hd.nonneg fun z => by
    rw [Polarized.raw,blend,show 2*linear E.warning z*linear E.warning z =
      2*linear E.warning z^2 by ring]
    positivity
  have hx := mul_le_mul_of_nonneg_right hr hn
  rw [mul_assoc (1-1/30000)] at hx
  have hk := hx.trans (mul_le_mul_of_nonneg_left (form_bound h hp hc) (by norm_num))
  have hs : distance E ^ 2 ≤ E.hidden ^ 2 :=
    pow_le_pow_left₀ (distance_nonneg h) (min_le_right _ _) _
  have hb : 0 ≤ E.cost := by linarith only [hk₀, sq_nonneg E.hidden]
  rw [Experiment.identity h hp he,Experiment.field]
  linarith only [hu,mul_le_mul_of_nonneg_left hk P.rate.coe_nonneg,
    mul_le_mul_of_nonneg_right hl hb,hb,hs,hk₀]

#print axioms pointwise
#print axioms low013_of_schur

end BypassNext
