module
public import SPAnalysis.OrbitMatricesSound
import all SPAnalysis.OrbitMatricesSound
@[expose] public section


noncomputable section
open SurveyPropagation SurveyPropagation.Fourier Finset MeasureTheory
namespace SPA.Global.Reference
set_option maxRecDepth 8000
open ThreeBox Grid
open scoped NNReal

def dampAt (ρ : ℝ≥0) (w : SurveyPropagation.Law) (i : ℕ) := damping ρ w (i/65) (((i%65:ℕ):ℝ)/8)
def highValue (ρ : ℝ≥0) (w : SurveyPropagation.Law) (n r : ℕ) :=
  ∑ j ∈ range 448,actualW n (65+j) r*damping ρ w n (((65+j:ℕ):ℝ)/8)

private theorem flatten (m n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (m*n),f i)=∑ q ∈ range m,∑ j ∈ range n,f (q*n+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem mesh_decomposition (ρ : ℝ≥0) (w : SurveyPropagation.Law) (r : ℕ) (hr : r < 64) :
    finiteMesh (dampedMomentCell ρ w (orders[r]!-1) 18) 8 512 =
      (∑ i ∈ range 1235,weightMatrix i r*dampAt ρ w i)+(∑ n ∈ range 19,highValue ρ w n r) := by
  let h := orders[r]!
  let cell := dampedMomentCell ρ w (h-1) 18
  let v (n j : ℕ) := actualW n j r*damping ρ w n ((j:ℝ)/8)
  have idh : (((h-1:ℕ):ℝ)+1)=(h:ℝ) := by exact_mod_cast Nat.sub_add_cancel (order_range ⟨r,hr⟩).1
  have col (j : ℕ) : (∑ n ∈ range 19,v n j) = 4*cell ((j:ℝ)/8)/(if j=0 then 32 else 16) := by
    simp only [cell,dampedMomentCell,idh,Finset.mul_sum,Finset.sum_div]
    apply sum_congr rfl; intro n _
    dsimp only [v,actualW,h]; ring
  have both : (∑ n ∈ range 19,∑ j ∈ range 513,v n j)=finiteMesh cell 8 512 := by
    rw [sum_comm]; simp_rw [col]
    rw [sum_range_succ' _ 512]
    simp only [Nat.add_one_ne_zero,if_false,eq_self,if_true,Nat.cast_zero,zero_div,Nat.cast_add_one,finiteMesh]
    rw [←Finset.sum_div,←Finset.mul_sum]; ring
  rw [←both]
  have split (n : ℕ) : (∑ j ∈ range 513,v n j)=(∑ j ∈ range 65,v n j)+highValue ρ w n r :=
    sum_range_add (f:=v n) 65 448
  simp_rw [split,sum_add_distrib]
  congr 1
  rw [show 1235=19*65 by decide,flatten]
  apply sum_congr rfl; intro n _
  apply sum_congr rfl; intro j hj
  have LT := mem_range.mp hj
  have d : (n*65+j)/65=n := by omega
  have m : (n*65+j)%65=j := by omega
  simp only [weightMatrix,dampAt,v,d,m]

theorem high_cell_bound (m : OrbitMatrices) (checked : CheckedMatrices m) (ρ : ℝ≥0) (w : SurveyPropagation.Law)
    (n r : ℕ) (hn : n < 19) (hr : r < 64) {top : ℤ} (maxD : damping ρ w n 0≤value top) :
    value (downProduct (min 0 (toGrid ((m.high[n]!)[r]!)).lo) top)≤highValue ρ w n r ∧
      highValue ρ w n r≤value (upProduct (max 0 (toGrid ((m.high[n]!)[r]!)).hi) top) := by
  let D := damping ρ w n 0
  have dp : 0<D := Real.exp_pos _
  let s (j : ℕ) := damping ρ w n (((65+j:ℕ):ℝ)/8)/D
  have s0 (j : ℕ) : 0≤s j := div_nonneg (Real.exp_nonneg _) dp.le
  have s1 (j : ℕ) : s j≤1 := (div_le_one dp).mpr (damping_frequency ρ w n _).2
  have B := checked.high n hn r hr s s0 s1
  let g := toGrid ((m.high[n]!)[r]!)
  let a := ∑ j ∈ range 448,actualW n (j+65) r*s j
  change value g.lo≤a ∧ a≤value g.hi at B
  have eqn : highValue ρ w n r=a*D := by
    dsimp only [highValue,a,s]; rw [sum_mul]; apply sum_congr rfl; intro j _
    rw [show j+65=65+j by omega]; field_simp
  rw [eqn]
  have l := mul_le_mul_of_nonneg_right ((min_le_right 0 (value g.lo)).trans B.1) dp.le
  have u := mul_le_mul_of_nonneg_right (B.2.trans (le_max_right 0 (value g.hi))) dp.le
  refine ⟨(down_le _ _).trans ?_,le_trans ?_ (le_up _ _)⟩
  · rw [value_min,value_zero]; exact (mul_le_mul_of_nonpos_left maxD (min_le_left _ _)).trans l
  · rw [value_max,value_zero]; exact u.trans (mul_le_mul_of_nonneg_left maxD (le_max_left _ _))

theorem field_mass_eq (k : ℕ) (hk : 2<k) (x : SurveyPropagation.Law) (hf : finiteInverse x) :
    let w := productLaw (k-1) (by omega) x
    (∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w:Measure Message))=Common.warningTail k x := by
  let w := productLaw (k-1) (by omega) x
  have pt (p : Message) : (p:ℝ)^2/(1-(p:ℝ))=(1-(p:ℝ))⁻¹-1-(p:ℝ) := by
    field_simp [(sub_pos.mpr p.2.2).ne']; ring
  have f := finiteInverse_productLaw (k-1) (by omega) x hf
  have im : Integrable (fun p : Message => (p:ℝ)) (w:Measure Message) := by simpa using integrable_monomial w 1
  dsimp only; change (∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w:Measure Message))=_
  simp_rw [pt]
  have fs : Integrable (fun p : Message => (1-(p:ℝ))⁻¹-1) (w:Measure Message) := f.sub (integrable_const 1)
  rw [integral_sub fs im,integral_sub (f := fun p : Message => (1-(p:ℝ))⁻¹) (g := fun _ => 1) f (integrable_const 1)]
  have first := productLaw_moment (k-1) (by omega) x 1
  change SurveyPropagation.moment w 1=_ at first
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  have mean : (∫ p : Message, (p:ℝ) ∂(w:Measure Message))=SurveyPropagation.moment w 1 := by simp [SurveyPropagation.moment]
  rw [mean,first]; exact Common.inverse_warning_tail k hk x hf

end SPA.Global.Reference
