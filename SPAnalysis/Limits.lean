module
public import SPAnalysis.Update
import all SPAnalysis.Update
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology NNReal

namespace SurveyPropagation

/-- A law together with its certified class membership. Its metric is supplied
by the class, independently of the weak topology on all probability laws. -/
@[ext] structure ClassLaw (K : Set Law) where
  law : Law
  member : law ∈ K

def classUpdate (k : ℕ) (hk : 2 < k) (α : ℝ≥0) {K : Set Law}
    (hi : MapsTo (update k hk α) K K) (x : ClassLaw K) : ClassLaw K :=
  ⟨update k hk α x.law, hi x.member⟩

/-- From class entry and contraction to a unique fixed law in K and weak
convergence of the full ordinary orbit, including its initial segment. -/
theorem selected_on_panel (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (K : Set Law)
    [MetricSpace (ClassLaw K)] [CompleteSpace (ClassLaw K)]
    (hweak : Continuous (ClassLaw.law (K := K)))
    (hi : MapsTo (update k hk α) K K) (N : ℕ) (hN : ordinary k hk α N ∈ K)
    {q : ℝ≥0} (hc : ContractingWith q (classUpdate k hk α hi)) :
    ∃ η ∈ K, update k hk α η = η ∧
      Tendsto (ordinary k hk α) atTop (𝓝 η) ∧
      ∀ z ∈ K, update k hk α z = z → z = η := by
  let z : ClassLaw K := ⟨ordinary k hk α N, hN⟩
  let f := classUpdate k hk α hi
  letI : Nonempty (ClassLaw K) := ⟨z⟩
  let v := hc.fixedPoint f
  refine ⟨v.law, v.member, congrArg ClassLaw.law hc.fixedPoint_isFixedPt, ?_, ?_⟩
  · apply (tendsto_add_atTop_iff_nat N).mp
    have ht := (hweak.tendsto v).comp (hc.tendsto_iterate_fixedPoint z)
    have sem : Function.Semiconj ClassLaw.law f (update k hk α) := fun _ => rfl
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro n
    change (f^[n] z).law = (update k hk α)^[n+N] initial
    rw [Function.iterate_add_apply]
    exact sem.iterate_right n z
  · intro t ht hfix
    have h : IsFixedPt f (⟨t,ht⟩ : ClassLaw K) := ClassLaw.ext hfix
    exact congrArg ClassLaw.law (hc.fixedPoint_unique h)

def selectedScore (k : ℕ) (hk : 2 < k) (η : ℝ → Law) (a : ℝ) : ℝ :=
  score k hk a.toNNReal (η a)

def slopeTerm (k : ℕ) (x : Law) (j : ℕ) : ℝ := (moment x (j+1))^k / (j+1 : ℕ)

theorem moment_nonneg (x : Law) (h : ℕ) : 0 ≤ moment x h :=
  integral_nonneg (fun r => pow_nonneg r.2.1 h)

theorem mean_pow_le_slope (k : ℕ) (x : Law) (hs : Summable (slopeTerm k x)) :
    (moment x 1)^k ≤ ∑' j, slopeTerm k x j := by
  have h := hs.le_tsum 0 (fun j _ => div_nonneg (pow_nonneg (moment_nonneg x (j+1)) _) (by positivity))
  simpa [slopeTerm] using h

/-- A lower slope bound and the trial margins imply the two score signs.
All densities are real, including the endpoints of the interval. -/
theorem signs_from_margins {g : ℝ → ℝ} {l t r slope lower upper gain : ℝ}
    (hlt : l ≤ t) (htr : t ≤ r) (hc : ContinuousOn g (Icc l r))
    (hd : DifferentiableOn ℝ g (interior (Icc l r)))
    (hs : ∀ a ∈ interior (Icc l r), slope ≤ deriv g a)
    (hl : lower ≤ g t) (hu : g t ≤ upper + gain)
    (leftMargin : upper + gain < slope*(t-l))
    (rightMargin : -lower < slope*(r-t)) : g l < 0 ∧ 0 < g r := by
  have h := (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv hc hd hs
  have hl' := h l ⟨le_rfl, hlt.trans htr⟩ t ⟨hlt,htr⟩ hlt
  have hr' := h t ⟨hlt,htr⟩ r ⟨hlt.trans htr,le_rfl⟩ htr
  constructor <;> linarith

/-- The IVT and uniqueness apply to the selected SP score on the entire
density interval, even when the sign tests use a much narrower bracket. -/
theorem unique_zero_from_derivative (k : ℕ) (hk : 2 < k) (η : ℝ → Law)
    {a l r b : ℝ} (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
    (hc : ContinuousOn (selectedScore k hk η) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (selectedScore k hk η)
      (∑' j, slopeTerm k (η t) j) t)
    (hs : ∀ t ∈ Ioo a b, Summable (slopeTerm k (η t)))
    (hm : ∀ t ∈ Ioo a b, 0 < moment (η t) 1)
    (hl : selectedScore k hk η l < 0) (hr : 0 < selectedScore k hk η r) :
    ∃ z ∈ Ioo l r, selectedScore k hk η z = 0 ∧
      ∀ t ∈ Icc a b, selectedScore k hk η t = 0 → t = z := by
  have hmono : StrictMonoOn (selectedScore k hk η) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ht).deriv]
    exact (pow_pos (hm t ht) k).trans_le (mean_pow_le_slope k (η t) (hs t ht))
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc hal hrb
  obtain ⟨z,hz,hzero⟩ := intermediate_value_Ioo hlr (hc.mono hsub) (show (0:ℝ) ∈ _ from ⟨hl,hr⟩)
  refine ⟨z,hz,hzero,?_⟩
  intro t ht hzero'
  exact hmono.injOn ht (hsub ⟨hz.1.le,hz.2.le⟩) (hzero'.trans hzero.symm)

end SurveyPropagation
