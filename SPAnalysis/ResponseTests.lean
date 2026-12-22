module
public import SPAnalysis.ScoreGain
import all SPAnalysis.ScoreGain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology Interval BigOperators

namespace SurveyPropagation.Response

abbrev Pair := Factor × Factor

def pairLaw (ρ : ℝ≥0) (w : Law) : ProbabilityMeasure Pair := (signLaw ρ w).prod (signLaw ρ w)

def addMark (first : Bool) (ab : Pair) (p : Message) : Pair :=
  if first then (SurveyPropagation.insert ab.1 p,ab.2) else (ab.1,SurveyPropagation.insert ab.2 p)

private theorem addMark_meas (first : Bool) : Measurable (fun z : Pair × Message => addMark first z.1 z.2) := by
  cases first <;> simp only [addMark, Bool.false_eq_true, if_false, if_true] <;> unfold SurveyPropagation.insert <;> fun_prop

def markedLaw (ρ : ℝ≥0) (w v : Law) (side : Bool) : ProbabilityMeasure Pair :=
  ((pairLaw ρ w).prod v).map (fun z => addMark side z.1 z.2)

def mean (μ : ProbabilityMeasure Pair) (f : Pair → ℝ) : ℝ := ∫ z, f z ∂(μ : Measure Pair)

def insertionChange (ρ : ℝ≥0) (w u v : Law) (f : Pair → ℝ) : ℝ :=
  (mean (markedLaw ρ w v true) f+mean (markedLaw ρ w v false) f)-
    (mean (markedLaw ρ w u true) f+mean (markedLaw ρ w u false) f)

def monomial (i j : ℕ) (z : Pair) : ℝ := (z.1:ℝ)^i*(z.2:ℝ)^j

inductive IsPolynomial : (Pair → ℝ) → Prop where
  | atom (i j : ℕ) : IsPolynomial (monomial i j)
  | add {f g} : IsPolynomial f → IsPolynomial g → IsPolynomial (fun z => f z+g z)
  | scale (a : ℝ) {f} : IsPolynomial f → IsPolynomial (fun z => a*f z)

theorem IsPolynomial.mono_mul (i j : ℕ) {f : Pair → ℝ} (hf : IsPolynomial f) :
    IsPolynomial (fun z => monomial i j z*f z) := by
  induction hf with
  | atom l m =>
    convert IsPolynomial.atom (i+l) (j+m) using 1
    funext z; unfold monomial; rw [pow_add,pow_add]; ring
  | add _ _ a b =>
    convert a.add b using 1
    funext z; ring
  | scale c _ h =>
    convert h.scale c using 1
    funext z; ring

theorem IsPolynomial.mul {f g : Pair → ℝ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun z => f z*g z) := by
  induction hf with
  | atom i j => exact hg.mono_mul i j
  | add _ _ a b => convert a.add b using 1; funext z; ring
  | scale c _ a => convert a.scale c using 1; funext z; ring

theorem IsPolynomial.const (a : ℝ) : IsPolynomial (fun _ => a) := by
  simpa [monomial] using (IsPolynomial.atom 0 0).scale a

theorem IsPolynomial.sub {f g : Pair → ℝ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun z => f z-g z) := by
  simpa only [neg_one_mul,←sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem IsPolynomial.pow {f : Pair → ℝ} (hf : IsPolynomial f) (n : ℕ) :
    IsPolynomial (fun z => f z^n) := by
  induction n with
  | zero => simpa using IsPolynomial.const 1
  | succ n h => simpa only [pow_succ] using h.mul hf

theorem IsPolynomial.meas {f : Pair → ℝ} (hf : IsPolynomial f) : Measurable f := by
  induction hf with
  | atom i j => unfold monomial; fun_prop
  | add _ _ a b => exact a.add b
  | scale c _ a => exact measurable_const.mul a

theorem IsPolynomial.bounded {f : Pair → ℝ} (hf : IsPolynomial f) : ∃ C : ℝ, ∀ z, |f z| ≤ C := by
  induction hf with
  | atom i j =>
    refine ⟨1,fun z => ?_⟩
    rw [monomial,abs_of_nonneg (mul_nonneg (pow_nonneg z.1.2.1.le _) (pow_nonneg z.2.2.1.le _))]
    exact mul_le_one₀ (pow_le_one₀ z.1.2.1.le z.1.2.2) (pow_nonneg z.2.2.1.le _)
      (pow_le_one₀ z.2.2.1.le z.2.2.2)
  | add _ _ a b =>
    obtain ⟨A,ha⟩ := a; obtain ⟨B,hb⟩ := b
    exact ⟨A+B,fun z => (abs_add_le _ _).trans (add_le_add (ha z) (hb z))⟩
  | scale c _ h =>
    obtain ⟨C,hc⟩ := h
    exact ⟨|c| * C,fun z => (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hc z) (abs_nonneg c))⟩

theorem IsPolynomial.int {f : Pair → ℝ} (hf : IsPolynomial f) (μ : ProbabilityMeasure Pair) :
    Integrable f (μ : Measure Pair) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact (integrable_const C).mono' hf.meas.aestronglyMeasurable (ae_of_all _ hC)

private theorem mean_add {f g : Pair → ℝ} (hf : IsPolynomial f) (hg : IsPolynomial g) (μ : ProbabilityMeasure Pair) :
    mean μ (fun z => f z+g z)=mean μ f+mean μ g := integral_add (hf.int μ) (hg.int μ)

private theorem mean_scale (f : Pair → ℝ) (a : ℝ) (μ : ProbabilityMeasure Pair) :
    mean μ (fun z => a*f z) = a*mean μ f := integral_const_mul _ _

private theorem power_mean (ρ : ℝ≥0) (w : Law) (i j : ℕ) :
    mean (pairLaw ρ w) (monomial i j) =
      Real.exp ((ρ:ℝ)*(warningPower w i-1+ (warningPower w j-1))) := by
  change (∫ z : Pair, (z.1:ℝ)^i*(z.2:ℝ)^j ∂(signLaw ρ w : Measure Factor).prod (signLaw ρ w : Measure Factor)) = _
  rw [integral_prod_mul (fun a : Factor => (a:ℝ)^i) (fun b : Factor => (b:ℝ)^j),factor_power,factor_power,←Real.exp_add,mul_add]

private theorem power_marked (ρ : ℝ≥0) (w v : Law) (side : Bool) (i j : ℕ) :
    mean (markedLaw ρ w v side) (monomial i j) =
      mean (pairLaw ρ w) (monomial i j)*warningPower v (if side then i else j) := by
  unfold mean markedLaw
  rw [ProbabilityMeasure.toMeasure_map,integral_map (addMark_meas side).aemeasurable (IsPolynomial.atom i j).meas.aestronglyMeasurable]
  have eqn (z : Pair × Message) :
      monomial i j (addMark side z.1 z.2) = monomial i j z.1*(1-(z.2:ℝ))^(if side then i else j) := by
    cases side <;> simp [addMark,monomial,SurveyPropagation.insert,mul_pow] <;> ring
  simp_rw [eqn]
  change (∫ z, monomial i j z.1*(1-(z.2:ℝ))^(if side then i else j) ∂(pairLaw ρ w : Measure Pair).prod (v : Measure Message))=_
  exact integral_prod_mul (μ := (pairLaw ρ w : Measure Pair)) (ν := (v : Measure Message)) (monomial i j) (fun p : Message => (1-(p:ℝ))^(if side then i else j))

/-- Ordinary differentiation on the line applies to each polynomial in
the two sign factors. The warning law is mixed on the unit segment. -/
def HasExtension (ρ : ℝ≥0) (u v : Law) (f : Pair → ℝ) : Prop :=
  ∃ F G : ℝ → ℝ, Continuous G ∧ (∀ z, HasDerivAt F (G z) z) ∧
    ∀ s : Icc (0:ℝ) 1, F s = mean (pairLaw ρ (mixedWarnings u v s)) f ∧
      G s = (ρ:ℝ)*insertionChange ρ (mixedWarnings u v s) u v f

theorem polynomial_extension (ρ : ℝ≥0) (u v : Law) {f : Pair → ℝ} (hf : IsPolynomial f) :
    HasExtension ρ u v f := by
  induction hf with
  | atom i j =>
    let A (n : ℕ) (s : ℝ) := (1-s)*warningPower u n+s*warningPower v n
    let c := (warningPower v i-warningPower u i)+(warningPower v j-warningPower u j)
    let F (s : ℝ) := Real.exp ((ρ:ℝ)*(A i s-1+(A j s-1)))
    refine ⟨F,fun s => (ρ:ℝ)*c*F s,by dsimp [F,A]; fun_prop,?_,?_⟩
    · intro s
      have hA (l : ℕ) : HasDerivAt (A l) (warningPower v l-warningPower u l) s := by
        convert! (((hasDerivAt_id s).const_sub 1).mul_const (warningPower u l)).add
          ((hasDerivAt_id s).mul_const (warningPower v l)) using 1 <;> ring
      have dh := ((((hA i).sub_const 1).add ((hA j).sub_const 1)).const_mul (ρ:ℝ)).exp
      convert! dh using 1 <;> dsimp [F,A,c] <;> ring
    · intro s
      have eqn : F s = mean (pairLaw ρ (mixedWarnings u v s)) (monomial i j) := by
        rw [power_mean,mixedWarnings_power,mixedWarnings_power]
      refine ⟨eqn,?_⟩
      dsimp only
      rw [eqn]
      simp only [insertionChange,power_marked,if_true,if_false,Bool.false_eq_true]
      dsimp only [c]
      ring
  | add hf hg a b =>
    obtain ⟨F,G,cg,df,hf'⟩ := a
    obtain ⟨H,J,cj,dh,hg'⟩ := b
    refine ⟨fun s => F s+H s,fun s => G s+J s,cg.add cj,fun s => (df s).add (dh s),?_⟩
    intro s
    constructor
    · dsimp only
      rw [(hf' s).1,(hg' s).1,mean_add hf hg]
    · dsimp only
      rw [(hf' s).2,(hg' s).2]
      simp only [insertionChange,mean_add hf hg]; ring
  | scale a hf h =>
    obtain ⟨F,G,cg,df,eqn⟩ := h
    refine ⟨fun s => a*F s, fun s => a*G s,continuous_const.mul cg,fun s => (df s).const_mul a,?_⟩
    intro s
    constructor
    · dsimp only
      rw [(eqn s).1,mean_scale]
    · dsimp only
      rw [(eqn s).2]; simp only [insertionChange,mean_scale]; ring

end SurveyPropagation.Response

