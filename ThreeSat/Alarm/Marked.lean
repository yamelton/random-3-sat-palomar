module
public import MeasurePort
public import ThreeSat.Alarm.Factor
import all ThreeSat.Alarm.Factor
@[expose] public section


/-! The limiting first moment recursion for the clause side. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant

open MeasureTheory ThreeSat.Limits ThreeSat.Tree ThreeSat.Stability

variable {S : ℕ → Scheme} {r B τ : ℝ} {T : Process} {L : Branch T} {k : ℕ}


def mass (L : Branch T) (i : ℕ) := ∫ z, value z^i * prob z ∂L.law

theorem mass_mean (L : Branch T) (i : ℕ) :
    Mean L.law (fun z => value z^i * prob z) (mass L i) :=
  Mean.of_int (bounded' (by fun_prop)
    (fun z => ok_mul (ok_pow (Set.Ico_subset_Icc_self (value_range z)) _) (prob_range _)))

theorem plain_mean (L : Branch T) (i : ℕ) :
    Mean L.law (fun z => value z^i) (moment T.data.ν i) :=
  mean_pull childX_meas L.survey (T.data.means_v i)

theorem ordinary (L : Branch T) (i : ℕ) :
    Mean L.pairLaw (fun z => (pairStrength z).val^i) (moment T.data.ν i ^ 2) := by
  refine ((plain_mean L i).prod (plain_mean L i)).congr (fun z => ?_) (sq _).symm
  exact (mul_pow (value z.1) (value z.2) i).symm

theorem marked (L : Branch T) (i : ℕ) :
    Mean L.pairLaw (fun z => multiplier i (pairStrength z) * marks.hit z)
      ((moment T.data.ν (i+1) + mass L i)^2 - moment T.data.ν (i+1)^2) := by
  have hh := (plain_mean L (i+1)).add (mass_mean L i)
  refine ((hh.prod hh).sub (ordinary L (i+1))).congr (fun z => ?_) (by simp only [sq])
  have he : (1-(pairStrength z).val)*marks.hit z = raw z :=
    (mul_comm _ _).trans (marks_intensity z)
  rw [multiplier,mul_assoc,he]
  change _ - (value z.1*value z.2)^(i+1) = (value z.1*value z.2)^i * raw z
  simp only [pow_succ,mul_pow,Tree.raw]
  ring

def Follows (S : ℕ → Scheme) (k : ℕ) (L : Branch T) :=
  ∀ i, Tendsto (fun n => flagged (S n) n true k i) atTop (𝓝 (mass L i))

def one (S : Scheme) (n k : ℕ) (x : Hist) : Info.Point :=
  (S.estimate false n x,⟨tries S n false k x,tries_ok S n false k x⟩)

def branchPoint (z : Siblings) : Info.Point :=
  (pairStrength z,⟨marks.hit z,marks.range z⟩)

@[fun_prop] theorem bp_meas : Measurable branchPoint := by
  unfold branchPoint
  exact pair_meas.prodMk marks.mh.subtype_mk

def finite (S : Scheme) (n k : ℕ) := (S.history false n).map (one S n k)
def limiting (L : Branch T) := L.pairLaw.map branchPoint
instance lim_prob (L : Branch T) : IsProbabilityMeasure (limiting L) :=
  Measure.isProbabilityMeasure_map bp_meas.aemeasurable

def markPower (i : ℕ) (z : Info.Point) := multiplier i (Info.x z) * Info.X z
@[fun_prop] theorem mark_meas (i : ℕ) : Measurable (markPower i) := by
  unfold markPower multiplier; fun_prop

variable (h : Family S r B τ) (hs : Standard S T)
include h hs

theorem plain (L : Branch T) (k i : ℕ) :
    Tracks (fun n => finite (S n) n k) (limiting L) (fun z => Info.x z ^ i) := by
  have hh := ordinary L i
  have hi : Mean (limiting L) (fun z => Info.x z ^ i) (moment T.data.ν i ^ 2) := by
    have hm : Measurable (fun z => Info.x z ^ i) := by fun_prop
    refine ⟨(integrable_map_measure hm.aestronglyMeasurable bp_meas.aemeasurable).mpr
      hh.integrable,?_⟩
    rw [limiting,integral_map bp_meas.aemeasurable hm.aestronglyMeasurable]
    exact hh.eq
  refine Tracks.of_mean hi (near ((hs.estimate h i).pow 2) ((h.spread false).scale i)
    (fun n => ?_))
  have he := power_error (S n) n false i
  rw [column_pow] at he
  exact he

theorem mark_limit (hc : Follows S k L) (i : ℕ) :
    Tracks (fun n => finite (S n) n k) (limiting L) (markPower i) := by
  have hh := marked L i
  have hi : Mean (limiting L) (markPower i)
      ((moment T.data.ν (i+1) + mass L i)^2 - moment T.data.ν (i+1)^2) := by
    refine ⟨(integrable_map_measure (mark_meas i).aestronglyMeasurable
      bp_meas.aemeasurable).mpr hh.integrable,?_⟩
    rw [limiting,integral_map bp_meas.aemeasurable (mark_meas i).aestronglyMeasurable]
    exact hh.eq
  have hp := hs.estimate h (i+1)
  exact Tracks.of_mean hi (near (((hp.add (hc i)).pow 2).sub (hp.pow 2))
    ((h.spread false).scale ((i:ℝ)+1)) (fun n => clause_error (S n) n k i))

end ThreeSat.Alarm
