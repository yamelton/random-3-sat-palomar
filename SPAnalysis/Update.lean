module
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section


/-! The ordinary SP map. A probability measure on messages is the input to
each step. Product measures implement independent sampling. The mixture over
the Poisson count is taken before the two independent signs are combined. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace SurveyPropagation

abbrev Message := Set.Ico (0 : ℝ) 1
abbrev Factor := Set.Ioc (0 : ℝ) 1
abbrev Law := ProbabilityMeasure Message

def half : Message := ⟨1/2, by constructor <;> norm_num⟩
def initial : Law := diracProba half

/-- The product of a nonempty finite collection of messages is a message. -/
def leafProduct {n : ℕ} (hn : 0 < n) (x : Fin n → Message) : Message := by
  let j : Fin n := ⟨0, hn⟩
  refine ⟨∏ i, (x i : ℝ), Finset.prod_nonneg (fun i _ => (x i).2.1), ?_⟩
  have rest := Finset.prod_le_one₀ (s := Finset.univ.erase j)
    (f := fun i => (x i : ℝ)) (fun i _ => (x i).2.1) (fun i _ => (x i).2.2.le)
  calc ∏ i, (x i : ℝ) = (∏ i ∈ Finset.univ.erase j, (x i : ℝ)) * (x j : ℝ) :=
          (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
       _ ≤ 1 * (x j : ℝ) := mul_le_mul_of_nonneg_right rest (x j).2.1
       _ < 1 := by simpa using (x j).2.2

@[fun_prop] theorem measurable_leafProduct {n : ℕ} (hn : 0 < n) :
    Measurable (leafProduct hn) := by
  apply Measurable.subtype_mk
  change Measurable (fun x : Fin n → Message => ∏ i, (x i : ℝ))
  fun_prop

def iid {X : Type*} [MeasurableSpace X] (n : ℕ) (μ : ProbabilityMeasure X) :
    ProbabilityMeasure (Fin n → X) :=
  ⟨Measure.pi (fun _ : Fin n => (μ : Measure X)), inferInstance⟩

def productLaw (n : ℕ) (hn : 0 < n) (x : Law) : Law :=
  (iid n x).map (measurable_leafProduct hn).aemeasurable

/-- Conditional sign factor at a fixed Poisson count, including count zero. -/
def signProduct {d : ℕ} (p : Fin d → Message) : Factor :=
  ⟨∏ i, (1 - (p i : ℝ)),
   Finset.prod_pos (fun i _ => sub_pos.mpr (p i).2.2),
   Finset.prod_le_one₀ (fun i _ => (sub_pos.mpr (p i).2.2).le)
                     (fun i _ => sub_le_self _ (p i).2.1)⟩

@[fun_prop] theorem measurable_signProduct (d : ℕ) : Measurable (@signProduct d) := by
  apply Measurable.subtype_mk
  change Measurable (fun p : Fin d → Message => ∏ i, (1 - (p i : ℝ)))
  fun_prop

def conditionalSign (w : Law) (d : ℕ) : ProbabilityMeasure Factor :=
  (iid d w).map (measurable_signProduct d).aemeasurable

def signLaw (rate : ℝ≥0) (w : Law) : ProbabilityMeasure Factor := by
  let P := ProbabilityTheory.poissonMeasure rate
  let ν := fun d => (conditionalSign w d : Measure Factor)
  refine ⟨P.bind ν, ⟨?_⟩⟩
  rw [Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable : AEMeasurable ν P)]
  simp [ν, P]

def normalizer (a b : Factor) : ℝ := a.val + b.val - a.val*b.val

theorem normalizer_pos (a b : Factor) : 0 < normalizer a b := by
  have h := mul_nonneg a.2.1.le (sub_nonneg.mpr b.2.2)
  dsimp [normalizer]
  nlinarith [b.2.1]

def root (a b : Factor) : Message := by
  refine ⟨a.val * (1-b.val) / normalizer a b, div_nonneg
    (mul_nonneg a.2.1.le (sub_nonneg.mpr b.2.2)) (normalizer_pos a b).le, ?_⟩
  apply (div_lt_one (normalizer_pos a b)).2
  dsimp [normalizer]
  linarith only [b.2.1]

@[fun_prop] theorem measurable_root : Measurable (fun ab : Factor × Factor => root ab.1 ab.2) := by
  apply Measurable.subtype_mk
  change Measurable (fun ab : Factor × Factor => (ab.1 : ℝ)*(1-(ab.2 : ℝ)) /
    ((ab.1 : ℝ)+(ab.2 : ℝ)-(ab.1 : ℝ)*(ab.2 : ℝ)))
  fun_prop

def countRate (k : ℕ) (α : ℝ≥0) : ℝ≥0 := k*α/2

def fields (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) : ProbabilityMeasure (Factor × Factor) :=
  let ν := signLaw (countRate k α) (productLaw (k-1) (by omega) x)
  ν.prod ν

def update (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) : Law :=
  (fields k hk α x).map (fun x => root x.1 x.2)

def ordinary (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (n : ℕ) : Law := (update k hk α)^[n] initial

def logCost (r : Message) : ℝ := -Real.log (1-(r:ℝ))

def score (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) : ℝ :=
  (∫ ab, -Real.log (normalizer ab.1 ab.2) ∂(fields k hk α x : Measure (Factor × Factor))) -
  (k-1 : ℕ)*(α:ℝ)*(∫ r, logCost r ∂(productLaw k (by omega) x : Measure Message))

def moment (x : Law) (h : ℕ) : ℝ := ∫ r, (r:ℝ)^h ∂(x : Measure Message)

@[simp] theorem initial_moment (h : ℕ) : moment initial h = (1/2 : ℝ)^h := by
  change (∫ r : Message, (r:ℝ)^h ∂Measure.dirac half) = _
  simp [half]

/-- This is the real moment represented by the power of an input moment in
the Fourier and inverse-moment computations. -/
theorem productLaw_moment (n : ℕ) (hn : 0 < n) (x : Law) (h : ℕ) :
    moment (productLaw n hn x) h = (moment x h)^n := by
  unfold moment productLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_leafProduct hn).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun r : Message => (r:ℝ)^h) _)]
  change (∫ a : Fin n → Message, (∏ i, (a i : ℝ))^h ∂Measure.pi (fun _ => (x : Measure Message))) = _
  simpa only [Finset.prod_pow, Fintype.card_fin] using (integral_fintype_prod_eq_pow (ι := Fin n) (μ := (x : Measure Message))
    (fun r : Message => (r:ℝ)^h))

theorem one_sub_root (a b : Factor) : 1 - (root a b : ℝ) = (b:ℝ) / normalizer a b := by
  change 1 - (a:ℝ)*(1-(b:ℝ))/normalizer a b = _
  field_simp [(normalizer_pos a b).ne']
  unfold normalizer
  ring

theorem inverse_root (a b : Factor) :
    (1-(root a b : ℝ))⁻¹ = 1 + (a:ℝ)*((b:ℝ)⁻¹-1) := by
  rw [one_sub_root]
  field_simp [b.2.1.ne', (normalizer_pos a b).ne']
  unfold normalizer
  ring

end SurveyPropagation
