module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import Direct.Fields
import all Direct.Fields
@[expose] public section


/-! A one-warning lower bound for each moment of the new field.
Discard all counts except one after subtracting the old value.
For every other count the difference is nonnegative. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

def lift (k : ℕ) (b d : Factor) := (1-(b:ℝ)*d)^k
def base (k : ℕ) (b : Factor) := (1-(b:ℝ))^k
def single (k : ℕ) (p : Factor × Message) := lift k p.1 (strengthGap p.2)
def inserted (r : ℝ) (ν : Survey) (k : ℕ) :=
  ∫ p, single k p ∂(signs ν (rate r)).prod (warnings ν)

theorem lift_range (k : ℕ) (b d : Factor) : lift k b d ∈ Icc (0:ℝ) 1 := by
  have hn := sub_nonneg.mpr (mul_le_one₀ b.2.2 d.2.1.le d.2.2)
  exact ⟨pow_nonneg hn _,pow_le_one₀ hn (sub_le_self _ (mul_nonneg b.2.1.le d.2.1.le))⟩

theorem lift_ge (k : ℕ) (b d : Factor) : base k b ≤ lift k b d :=
  pow_le_pow_left₀ (sub_nonneg.mpr b.2.2)
    (sub_le_sub_left (mul_le_of_le_one_right b.2.1.le d.2.2) _) _

theorem single_mean (r : ℝ) (ν : Survey) (k : ℕ) :
    Mean ((signs ν (rate r)).prod (warnings ν)) (single k) (inserted r ν k) :=
  Mean.of_int (bounded' (by unfold single lift strengthGap; fun_prop)
    (fun p => lift_range k _ _))

theorem one_warning (ν : Survey) (a : ℝ≥0) (k : ℕ) (b : Factor) :
    poissonPMFReal a 1 *
      ((∫ w, single k (b,w) ∂warnings ν) - base k b) ≤
      (∫ d, lift k b d ∂signs ν a) - base k b := by
  let f := fun d => lift k b d - base k b
  have he : Measurable f := by unfold f lift; fun_prop
  have hi : Integrable (lift k b) (signs ν a) :=
    bounded' (by unfold lift; fun_prop) (lift_range k b)
  have hi' : Integrable f (signs ν a) := hi.sub (integrable_const _)
  have hs := mix_series a (warnings ν) sign_meas he hi'
  have hu := le_hasSum hs 1 (fun j _ => mul_nonneg (by rw [poissonPMFReal]; positivity)
    (integral_nonneg (fun _ => sub_nonneg.mpr (lift_ge k b _))))
  have hw : (∫ v, f (signOutput 1 v) ∂copies (warnings ν) 1) =
      (∫ w, single k (b,w) ∂warnings ν) - base k b := by
    have h₁ (v : Fin 1 → Message) : signOutput 1 v = strengthGap (v 0) := by
      exact Subtype.ext (Fin.prod_univ_one fun i => 1-(v i:ℝ))
    have hj : Integrable (fun w => single k (b,w)) (warnings ν) :=
      bounded' (by unfold single lift strengthGap; fun_prop) (fun w => lift_range k b _)
    simp_rw [h₁]
    have hq := integral_comp_eval (μ := fun _ : Fin 1 => warnings ν) (i:=0)
      (f:=fun w => single k (b,w)-base k b) (hj.sub (integrable_const _)).aestronglyMeasurable
    rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,one_smul] at hq
    exact hq
  rw [hw] at hu
  refine hu.trans_eq ?_
  change (∫ d, lift k b d - base k b ∂signs ν a) = _
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]

end Random3SAT.Direct
