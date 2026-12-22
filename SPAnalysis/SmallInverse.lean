module
public import CertifiedDecision
public import SPAnalysis.SmallRegions
import all SPAnalysis.SmallRegions
public meta import SPAnalysis.SmallRegions
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section


namespace SPA.Global
def warningHead (k : ℕ) (b : MomentBounds) : ℚ :=
  ∑ j ∈ Finset.range (headSize-1),(qHi b.upper[j+1]!)^(k-1)
def inverseTest (k i : ℕ) : Bool :=
  match groupBox k i with
  | none => false
  | some b =>
    let r := groupStop k i*k/2
    decide (r*(warningHead k b+qHi b.tail)≤34/25 ∧ (k=3 → r*(qHi b.upper[0]!)^(k-1)≤6/5))
theorem inverse_tests : (List.range 40).all (inverseTest 3)=true ∧ (List.range 16).all (inverseTest 4)=true := by record_decision

noncomputable section
open Set SurveyPropagation SurveyPropagation.TrialLaw
open scoped NNReal

private theorem exp_bound_34 : Real.exp (34/25)≤39/10 := by
  have h := Real.exp_bound' (x:=17/25) (by norm_num) (by norm_num) (n:=8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have p : Real.exp (17/25)≤1974/1000 := by linarith only [h]
  rw [show (34/25:ℝ)=17/25+17/25 by norm_num,Real.exp_add,←sq]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le p 2).trans (by norm_num)

/-- The actual SP update preserves the inverse-moment restriction on
every three- and four-SAT panel. -/
theorem small_inverse_update {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i)
    {x : SurveyPropagation.Law} (hx : x∈smallClass k i) :
    finiteInverse (update k (by omega) t.toNNReal x) ∧ inverseMoment (update k (by omega) t.toNNReal x)≤(groupCap k:ℝ) := by
  let b := panelBounds k i
  let ρ := countRate k t.toNNReal
  let r := (groupStop k i:ℝ)*k/2
  have eb := groupBox_present hk i
  obtain ⟨inp⟩ := small_moment_input hk i eb hx
  have tests : inverseTest k i=true := by
    rcases hk with rfl|rfl
    · exact List.all_eq_true.mp inverse_tests.1 i.val (List.mem_range.mpr i.isLt)
    · exact List.all_eq_true.mp inverse_tests.2 i.val (List.mem_range.mpr i.isLt)
  simp only [inverseTest,eb,decide_eq_true_eq] at tests
  have rate' : (ρ:ℝ)≤r := by
    obtain ⟨l,lt',tu⟩ := small_density_range hk i ht
    simp only [ρ,r,countRate,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat,Real.coe_toNNReal t (l.le.trans lt')]
    linarith only [mul_le_mul_of_nonneg_right tu (Nat.cast_nonneg (α:=ℝ) k)]
  let m j := (SurveyPropagation.moment x (j+2))^(k-1)
  have sm0 := (hasSum_moments _ (finiteInverse_productLaw (k-1) (by omega) x inp.inverse)).summable
  have sm : Summable m := by
    apply (summable_nat_add_iff 2).mpr sm0 |>.congr
    intro j; exact productLaw_moment _ _ _ _
  have tail := inp.tail
  have head (j : ℕ) (hj : j<headSize-1) : m j≤b.upper[j+1]!.upper^(k-1) :=
    pow_le_pow_left₀ (moment_nonneg _ _) (((inp.head (j+1) (by omega)).2.2.2.2).trans (inp.head _ (by omega)).2.1.2) _
  have hmass : (∑ j ∈ Finset.range (headSize-1),m j)≤(warningHead k b:ℝ) := by
    simp only [warningHead,Rat.cast_sum,Rat.cast_pow,cast_qHi]
    exact Finset.sum_le_sum fun j h => head j (Finset.mem_range.mp h)
  have split := sm.sum_add_tsum_nat_add (headSize-1)
  have mass : (∑' j,m j)≤(warningHead k b:ℝ)+b.tail.upper := by
    rw [←split]
    apply add_le_add hmass
    simpa only [m,show ∀ j : ℕ,j+(headSize-1)+2=j+(headSize+1) by intro j; unfold headSize; omega] using tail
  have ub : r*((warningHead k b:ℝ)+b.tail.upper)≤34/25 := by
    rw [←cast_qHi]
    simpa only [r,b,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr tests.1
  have scaled := mul_le_mul rate' mass (tsum_nonneg fun j => pow_nonneg (moment_nonneg _ _) _) (ρ.coe_nonneg.trans rate')
  have ex := Real.exp_le_exp.mpr (scaled.trans ub)
  have iv := inverse_update k (by omega) t.toNNReal x inp.inverse
  refine ⟨iv.1,?_⟩; rw [iv.2]
  change 1+Real.exp ((ρ:ℝ)*∑' j,m j)-Real.exp (-(ρ:ℝ)*(SurveyPropagation.moment x 1)^(k-1))≤_
  have bound := ex.trans exp_bound_34
  rcases hk with rfl|rfl
  · have mt : r*b.upper[0]!.upper^(3-1)≤6/5 := by
      rw [←cast_qHi]; simpa only [r,b,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using
        (Rat.cast_le (K:=ℝ)).mpr (tests.2 rfl)
    have h0 := inp.head 0 (by decide)
    have rateMean := (mul_le_mul rate' (pow_le_pow_left₀ (moment_nonneg x _) (h0.2.2.2.2.trans h0.2.1.2) 2)
      (pow_nonneg (moment_nonneg x _) 2) (ρ.coe_nonneg.trans rate')).trans mt
    have floor := Real.exp_le_exp.mpr (show -(2*Real.log 2)≤ -(ρ:ℝ)*(SurveyPropagation.moment x 1)^2 by
      linarith only [rateMean,Real.log_two_gt_d9])
    rw [Real.exp_neg,show 2*Real.log 2=(2:ℕ)*Real.log 2 by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)] at floor
    norm_num [groupCap] at floor ⊢; linarith only [floor,bound]
  · have pos := Real.exp_pos (-(ρ:ℝ)*(SurveyPropagation.moment x 1)^3)
    change 1+Real.exp ((ρ:ℝ)*∑' j,m j)-Real.exp (-(ρ:ℝ)*(SurveyPropagation.moment x 1)^3)≤5
    linarith only [bound,pos]

end
end SPA.Global
