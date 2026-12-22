module
public import SPAnalysis.ResolvedTotal
import all SPAnalysis.ResolvedTotal
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation.Fourier
namespace SPA.Global
set_option maxRecDepth 8000

private theorem gram_pair_int (n r c : ℕ) : Integrable (fun t => (coefficient (node n t) (r+1)).re*
    (coefficient (node n t) (c+1)).re*density n t) := by
  have h := L2.integrable_inner (𝕜:=ℝ) (coordVector r) (coordVector c)
  have sec := Measure.ae_count_iff.mp h.prod_right_ae n
  apply sec.congr
  filter_upwards [on_mode (coordVector_rep r) n,on_mode (coordVector_rep c) n] with t hr hc
  change inner ℝ (coordVector r (n,t)) (coordVector c (n,t))=_
  rw [hr,hc]; simp only [RCLike.inner_apply,conj_trivial]
  linear_combination ((coefficient (node n t) (r+1)).re*(coefficient (node n t) (c+1)).re)*(Real.sq_sqrt (density_nonneg n t))

private theorem form_congr {N : ℕ} (A B : Fin N → Fin N → ℝ) (e : ∀ i j,A i j=B i j) (v : Fin N → ℝ) :
    blockForm A v=blockForm B v := by rw [funext fun i => funext (e i)]

private theorem form_add {N : ℕ} (A B : Fin N → Fin N → ℝ) (v : Fin N → ℝ) :
    blockForm (fun i j => A i j+B i j) v=blockForm A v+blockForm B v := by
  simp only [blockForm,add_mul,Finset.sum_add_distrib,mul_add]

private theorem form_sum {N : ℕ} (s : Finset ℕ) (A : ℕ → Fin N → Fin N → ℝ) (v : Fin N → ℝ) :
    blockForm (fun i j => ∑ n ∈ s,A n i j) v=∑ n ∈ s,blockForm (A n) v := by
  induction s using Finset.induction_on with
  | empty => simp [blockForm]
  | insert i s hi ih => simp only [Finset.sum_insert hi,form_add,ih]

private theorem form_scale {N : ℕ} (A : Fin N → Fin N → ℝ) (c : ℝ) (v : Fin N → ℝ) :
    blockForm (fun i j => c*A i j) v=c*blockForm A v := by
  simp only [blockForm,mul_assoc,←Finset.mul_sum]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem form_product {N : ℕ} (p v : Fin N → ℝ) : blockForm (fun i j => p i*p j) v=(∑ i,v i*p i)^2 := by
  simp only [blockForm,mul_assoc,←Finset.mul_sum]
  have e : ∑ i,p i*v i=∑ i,v i*p i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [e,sq,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem form_diagonal {N : ℕ} (p v : Fin N → ℝ) :
    blockForm (fun i j => if i=j then p i else 0) v=∑ i,p i*(v i)^2 := by
  simp only [blockForm,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem physical_gram_form {N : ℕ} (v : Fin N → ℝ) (n : ℕ) (s b : ℝ) :
    blockForm (fun i j : Fin N => (physicalValues n s b).gram i.val j.val) v=fullGram v n := by
  let p (i : Fin N) (t : ℝ) := (coefficient (node n t) (i.val+1)).re
  let f (i j : Fin N) (t : ℝ) := p i t*p j t*density n t
  let μ := volume.restrict (Ioi (0:ℝ))
  have fi (i j : Fin N) : Integrable (f i j) μ := (gram_pair_int n i.val j.val).integrableOn
  let g (i : Fin N) (t : ℝ) := ∑ j,f i j t*v j
  have gi (i : Fin N) : Integrable (g i) μ := integrable_finset_sum _ (fun j _ => (fi i j).mul_const (v j))
  have row (i : Fin N) : (∫ t,g i t ∂μ) = ∑ j,(physicalValues n s b).gram i.val j.val*v j := by
    rw [show (∫ t,g i t ∂μ)=_ from integral_finset_sum _ (fun j _ => (fi i j).mul_const (v j))]
    simp only [integral_mul_const]; rfl
  change (∑ i,v i*(∑ j,(physicalValues n s b).gram i.val j.val*v j))=∫ t,harmonicMass v n t ∂μ
  simp_rw [←row,←integral_const_mul]
  rw [←integral_finset_sum _ (fun i _ => (gi i).const_mul (v i))]
  exact integral_congr_ae (ae_of_all _ (fun t => by
    simp only [g,f,p,harmonicMass,sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring))

def diagonalCost {N : ℕ} (v : Fin N → ℝ) (σ τ : ℝ) (a : ℕ → ℝ) :=
  ∑ i,(σ-τ)*(v i)^2/(a i.val*(i.val+1:ℕ))

theorem physical_form_identity {N : ℕ} (v : Fin N → ℝ) (zs : ThreeBox.Box) (ms : Array ModeTerm)
    (σ τ : ℝ) (a : ℕ → ℝ) :
    let V := fun n => physicalValues n zs[n]!.upper zs[8]!.upper
    blockForm (fun i j : Fin N => realEntry ms V σ τ zs[8]!.upper a (max i.val j.val) (min i.val j.val)) v =
      diagonalCost v σ τ a - gramComparison v zs ms := by
  let base := zs[8]!.upper
  let V := fun n => physicalValues n zs[n]!.upper base
  let R := realEntry ms V σ τ base a
  have gs (n i j : ℕ) : (V n).gram i j=(V n).gram j i := by
    dsimp only [V,physicalValues]; apply integral_congr_ae; exact ae_of_all _ fun t => by dsimp only; ring
  have sym (i j : ℕ) : R i j=R j i := by
    unfold R realEntry; congr 1
    · by_cases eq : i=j
      · rw [eq]
      · simp [realInitial,eq,Ne.symm eq]
    · apply Finset.sum_congr rfl; intro n _
      unfold realContribution; rw [gs]; congr 1
      apply Finset.sum_congr rfl; intro l _; ring
  have sorted (i j : Fin N) : R (max i.val j.val) (min i.val j.val)=R i.val j.val := by
    rcases le_total i.val j.val with h|h
    · rw [max_eq_right h,min_eq_left h,sym]
    · rw [max_eq_left h,min_eq_right h]
  change blockForm (fun i j : Fin N => R (max i.val j.val) (min i.val j.val)) v=_
  rw [form_congr _ _ sorted]
  change blockForm (fun i j : Fin N => realInitial σ τ base a i.val j.val+
    ∑ n ∈ Finset.range ms.size,realContribution ms[n]! (V n) i.val j.val) v=_
  rw [form_add,form_sum]
  have initial : blockForm (fun i j : Fin N => realInitial σ τ base a i.val j.val) v =
      diagonalCost v σ τ a-base*diagonalGram v := by
    have e (i j : Fin N) : realInitial σ τ base a i.val j.val =
        if i=j then (σ-τ)/(a i.val*(i.val+1:ℕ))-base/(i.val+1:ℕ) else 0 := by
      by_cases eq : i=j
      · simp [realInitial,eq]
      · simp [realInitial,eq,show i.val≠j.val from fun h => eq (Fin.ext h)]
    rw [form_congr _ _ e,form_diagonal,diagonalCost,diagonalGram,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have term (n : ℕ) : blockForm (fun i j : Fin N => realContribution ms[n]! (V n) i.val j.val) v =
      -((zs[n]!.upper-base)*fullGram v n)+summedCorrection v n ms[n]! := by
    let m := ms[n]!
    let p (j : ℕ) (i : Fin N) := (V n).average j i.val
    change blockForm (fun i j : Fin N => -((V n).difference*(V n).gram i.val j.val)+
      ∑ l ∈ Finset.range m.cells.size,max 0 m.cells[l]!.bound.lower*p l i*p l j) v=_
    rw [form_add,form_sum]
    congr 1
    · simp only [←neg_mul,form_scale]
      exact congrArg (fun z => -((V n).difference)*z) (physical_gram_form v n zs[n]!.upper base)
    · apply Finset.sum_congr rfl; intro l _
      simp_rw [mul_assoc,form_scale,form_product]; rfl
  simp_rw [term]
  rw [initial,gramComparison]
  simp only [base,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_sub_distrib]; ring

end SPA.Global
