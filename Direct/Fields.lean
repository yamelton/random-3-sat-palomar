module
public import Direct.Clause
import all Direct.Clause
@[expose] public section


/-! The moments of the original field and of a field with an additional
independent Poisson batch. The equality for the enlarged field follows
at each finite order, without identifying probability measures by moments. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

def rate (r : ℝ) : ℝ≥0 := (3*r/2).toNNReal

theorem rate_eq {r : ℝ} (hr : 0 ≤ r) : (rate r : ℝ) = 3*r/2 :=
  Real.coe_toNNReal _ (by positivity)

def signs (ν : Survey) (a : ℝ≥0) := mix a (warnings ν) signOutput

instance signs_prob (ν : Survey) (a : ℝ≥0) : IsProbabilityMeasure (signs ν a) :=
  mix_prob _ _ sign_meas

theorem sides_eq (r : ℝ) (ν : Survey) :
    sides r ν = (signs ν (rate r)).prod (signs ν (rate r)) := rfl

instance sides_prob (r : ℝ) (ν : Survey) : IsProbabilityMeasure (sides r ν) := by
  rw [sides_eq]
  infer_instance

theorem complement_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → ℝ} {b : ℕ → ℝ}
    (hm : Measurable x) (hb : ∀ p, x p ∈ Icc (0:ℝ) 1)
    (h : ∀ j : ℕ, Mean μ (fun p => x p ^ j) (b j)) (k : ℕ) :
    Mean μ (fun p => (1-x p)^k) (row k b) := by
  constructor
  · exact bounded' (by fun_prop) (b:=1) fun p =>
      ⟨pow_nonneg (sub_nonneg.mpr (hb _).2) _,
        pow_le_one₀ (sub_nonneg.mpr (hb _).2) (sub_le_self _ (hb _).1)⟩
  have he := integral_row (μ:=μ) (f:=fun p j => x p ^ j)
    (fun j => (h j).integrable) k
  simp_rw [row_pow,(h _).eq] at he
  exact he

theorem absence_mean (ν : Survey) (k : ℕ) :
    Mean (warnings ν) (fun x => (1-(x:ℝ))^k) (gapMoment (moment ν) k) :=
  complement_mean (x:=fun x : Message => (x:ℝ)) measurable_subtype_coe
    (fun x => Ico_subset_Icc_self x.2) (warning_moment ν) k

theorem power_mean (ν : Survey) (a : ℝ≥0) (k : ℕ) :
    Mean (signs ν a) (fun x => (x:ℝ)^k) (Real.exp (a*(gapMoment (moment ν) k-1))) := by
  apply Info.compound_mean (absence_mean ν k) a sign_meas (by fun_prop)
    (fun y => pow_nonneg y.2.1.le k)
  intro n v
  change (∏ i, (1-(v i:ℝ)))^k = _
  rw [Finset.prod_pow]

theorem sign_mean {r : ℝ} (hr : 0 ≤ r) (ν : Survey) (k : ℕ) :
    Mean (signs ν (rate r)) (fun x => (1-(x:ℝ))^k) (response r (moment ν) k) := by
  apply complement_mean (x:=fun x : Factor => (x:ℝ)) measurable_subtype_coe
    (fun x => Ioc_subset_Icc_self x.2) _ k
  intro j
  have h := power_mean ν (rate r) j
  rw [rate_eq hr] at h
  exact h

theorem extra_mean {r : ℝ} (hr : 0 ≤ r) (ν : Survey) (a : ℝ≥0) (k : ℕ) :
    Mean ((signs ν (rate r)).prod (signs ν a)) (fun p => (1-(p.1:ℝ)*p.2)^k)
      (response (r+2*a/3) (moment ν) k) := by
  apply complement_mean (x:=fun p : Factor × Factor => (p.1:ℝ)*p.2) (by fun_prop)
    (fun p => ⟨mul_nonneg p.1.2.1.le p.2.2.1.le,
      mul_le_one₀ p.1.2.2 p.2.2.1.le p.2.2.2⟩) _ k
  intro j
  refine ((power_mean ν (rate r) j).prod (power_mean ν a j)).congr ?_ ?_
  · intro p
    rw [mul_pow]
  rw [signMoment,rate_eq hr,← Real.exp_add]
  congr 1
  ring

end Random3SAT.Direct
