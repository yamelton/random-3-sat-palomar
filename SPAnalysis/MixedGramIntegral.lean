module
public import SPAnalysis.ResolvedCells
import all SPAnalysis.ResolvedCells
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

/-- The correction actually stored in one accepted matrix cell underestimates
the resolvent Gram integral for every interpolation between two input laws. -/
theorem mixed_gram_cell {k T d a : ℕ} {b : MomentBounds} {tables : Array ModeTables}
    {sigma tau dr wr : I} {result : GramResult} (tr : GramTrace k b tables sigma tau dr wr result)
    (built : fourierTables T d=some tables) (hk : 0<k-1)
    (x y : SurveyPropagation.Law) (hx : MomentInput k b x) (hy : MomentInput k b y) (s : Icc (0:ℝ) 1)
    (n j : ℕ) (small : n<8) (cell : j< mesh*T)
    (ρ : ℝ≥0) {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) (hs : sigma.Contains σ) (ht : tau.Contains τ)
    (hr : (scale dr k).Contains (2*(ρ:ℝ))) (v : Fin a → ℝ) :
    let w := mixedWarnings (productLaw (k-1) hk x) (productLaw (k-1) hk y) s
    let mode := tr.zeroBounds[n]!.upper
    let c := max 0 tr.modes[n]!.cells[j]!.bound.lower
    let l := (j:ℝ)/mesh
    let r := ((j+1:ℕ):ℝ)/mesh
    c*(∑ i,v i*((physicalValues n mode tr.zeroBounds[8]!.upper).average j i.val))^2 ≤
      ∫ t in l..r,(mode-resolventFactor σ τ (damping ρ w n t))*gramWeight n t*
        (∑ i,v i*gramFeature n (i.val+1) t)^2 := by
  let l := (j:ℝ)/mesh
  let r := ((j+1:ℕ):ℝ)/mesh
  let mode := tr.zeroBounds[n]!.upper
  let w := mixedWarnings (productLaw (k-1) hk x) (productLaw (k-1) hk y) s
  let c := max 0 tr.modes[n]!.cells[j]!.bound.lower
  let poly (i : Fin a) (t : ℝ) := polynomialValue t (rowReals n (i.val+1))
  have continuous_poly (i : Fin a) : Continuous (poly i) := by
    have h (p : List ℝ) : Continuous fun t => polynomialValue t p := by
      induction p with
      | nil => exact continuous_const
      | cons a p ih => exact continuous_const.add (continuous_id.mul ih)
    exact h _
  have m0 : (0:ℝ)< mesh := by norm_num [mesh]
  have l0 : 0≤l := by dsimp [l]; positivity
  have width : r-l=1/(mesh:ℝ) := by dsimp [l,r]; push_cast; ring
  have lr : l<r := by linarith only [width,one_div_pos.mpr m0]
  obtain ⟨_,len,table⟩ := fourier_tables_facts _ _ _ built
  have n9 : n<9 := by omega
  have nb := (damping_zero_data ((tabulate_success _ _ _ tr.zeroTable).2 n (len ▸ n9))).2.2.2.1
  have mt := table n n9
  have tf := accepted_mode_table n T d _ mt
  obtain ⟨z,zm,zp,lower⟩ := table_weight n T d _ mt (by omega) j cell
  obtain ⟨_,_,_,terms⟩ := mode_term_data ((tabulate_success _ _ _ tr.modeTable).2 n small)
  have av := (tf.regular (by omega)).2.1
  have val := (cell_term_data (terms j (by simpa [av,modeAverages] using cell))).1
  have point (t : ℝ) (inside : t ∈ Ioc l r) : c*(mesh:ℝ)≤(mode-resolventFactor σ τ (damping ρ w n t))*gramWeight n t := by
    have mx := stored_mode_bound tr built hk x hx n n n9 le_rfl t ρ t0 st hs ht hr
    have my := stored_mode_bound tr built hk y hy n n n9 le_rfl t ρ t0 st hs ht hr
    have cx := stored_cell_bound tr built hk x hx n j small cell t inside ρ t0 st hs ht hr
    have cy := stored_cell_bound tr built hk y hy n j small cell t inside ρ t0 st hs ht hr
    have sy := resolvent_mixed_upper ρ _ _ s n t t0 st mx my
    have fy := resolvent_mixed_upper ρ _ _ s n t t0 st cx.2 cy.2
    have h := correction_lower_bound nb cx.1 zm zp (lower t inside) fy sy
    dsimp only [c]; rw [val]; exact (le_div_iff₀ m0).mp h
  have check := weighted_quadratic_cell ρ w n l0 width t0 st poly continuous_poly v (le_max_left 0 _) point
  have pv (i : Fin a) (t : ℝ) (inside : t ∈ uIoc l r) : poly i t=gramFeature n (i.val+1) t :=
    row_value n i.val (l0.trans_lt (by rw [uIoc_of_le lr.le] at inside; exact inside.1))
  have avg (i : Fin a) : (∫ t in l..r,poly i t)/(r-l) = (physicalValues n mode tr.zeroBounds[8]!.upper).average j i.val := by
    rw [width,intervalIntegral.integral_congr_ae (ae_of_all _ (pv i))]
    simp only [physicalValues,one_div,div_inv_eq_mul,l,r,mul_comm]
  simp_rw [avg] at check
  refine check.trans_eq (intervalIntegral.integral_congr_ae ?_)
  exact ae_of_all _ fun t inside => by simp_rw [pv _ t inside]; rfl

end SPA.Global
