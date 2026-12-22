module
public import MeasurePort
public import Direct.OptExp
import all Direct.OptExp
public import Direct.Fields
import all Direct.Fields
@[expose] public section


/-! For a mixture of two laws the two children of a warning are
drawn independently. A mixed warning uses one child from each law. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


open ThreeSat.Upper (row_mul)

def mix (ν ξ : Survey) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Survey :=
  ⟨ENNReal.ofReal (1-t) • (ν : Measure Message) +
   ENNReal.ofReal t • (ξ : Measure Message), by
    constructor
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel,ENNReal.ofReal_one]⟩

theorem mix_moment (ν ξ : Survey) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (j : ℕ) :
    moment (mix ν ξ ht) j = (1-t) * moment ν j + t * moment ξ j := by
  let f : Message → ℝ := fun x => (x:ℝ)^j
  have he : Integrable f (ν : Measure Message) := (expectation ν j).integrable
  have hi : Integrable f (ξ : Measure Message) := (expectation ξ j).integrable
  change (∫ x, f x ∂(ENNReal.ofReal (1-t) • (ν : Measure Message) +
    ENNReal.ofReal t • (ξ : Measure Message))) = _
  rw [integral_add_measure (he.smul_measure ENNReal.ofReal_ne_top)
    (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
    smul_eq_mul, smul_eq_mul]
  rfl

def square (x : Message × Message) : Message :=
  ⟨(x.1:ℝ) * x.2, ThreeSat.Stability.mul_mem x.1.2 (Ico_subset_Icc_self x.2.2)⟩

def warn (ν ξ : Survey) : Measure Message :=
  ((ν : Measure Message).prod (ξ : Measure Message)).map square

instance (ν ξ : Survey) : IsProbabilityMeasure (warn ν ξ) :=
  Measure.isProbabilityMeasure_map (by unfold square; fun_prop : Measurable square).aemeasurable

theorem warn_moment (ν ξ : Survey) (j : ℕ) :
    Mean (warn ν ξ) (fun x => (x:ℝ)^j) (moment ν j * moment ξ j) := by
  refine ⟨ThreeSat.Stability.int_message _ j,?_⟩
  have hm : Measurable square := by unfold square; fun_prop
  rw [warn,integral_map hm.aemeasurable (by fun_prop)]
  refine (((expectation ν j).prod (expectation ξ j)).congr ?_).eq
  intro x
  simp only [square,mul_pow]

def cross (ν ξ : Survey) (k : ℕ) := row k (fun j => moment ν j * moment ξ j)

theorem cross_mean (ν ξ : Survey) (k : ℕ) :
    Mean (warn ν ξ) (fun x => (1-(x:ℝ))^k) (cross ν ξ k) :=
  complement_mean (x:=fun x : Message => (x:ℝ)) measurable_subtype_coe
    (fun x => Ico_subset_Icc_self x.2) (warn_moment ν ξ) k

theorem cross_preserves (ν ξ : Survey) : Preserves (cross ν ξ) :=
  Preserves.of_mean (y:=fun x : Message => 1-(x:ℝ))
    (fun x => ⟨sub_nonneg.mpr x.2.2.le,sub_le_self _ x.2.1⟩) (cross_mean ν ξ)

theorem self_cross (ν : Survey) : cross ν ν = gapMoment (moment ν) := by
  funext k
  simp only [cross,gapMoment,pow_two]

theorem mix_cross (ν ξ : Survey) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : ℕ) :
    cross (mix ν ξ ht) (mix ν ξ ht) k =
      (1-t)^2 * cross ν ν k + (2*t*(1-t) * cross ν ξ k + t^2 * cross ξ ξ k) := by
  unfold cross
  rw [← row_mul, ← row_mul k (2*t*(1-t)), ← row_mul k (t^2), ← row_add, ← row_add]
  congr 1
  funext j
  rw [mix_moment]
  ring

end Random3SAT.Optimal
