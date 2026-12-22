module
public import SPAnalysis.SiteQuadratureNodes
import all SPAnalysis.SiteQuadratureNodes
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.SiteQuadrature
set_option maxRecDepth 8000

theorem node_sum_eq_mesh (ρ : ℝ≥0) (w : SurveyPropagation.Law) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1),∑ j ∈ Finset.range 1025, siteValue ρ w n j) =
      finiteMesh (dampedSiteCell ρ w N) 16 1024 := by
  let cell := dampedSiteCell ρ w N
  have col (j : ℕ) : (∑ n ∈ Finset.range (N+1),siteValue ρ w n j) =
      4*cell ((j:ℝ)/16)/(if j=0 then 64 else 32) := by
    simp only [siteValue,←Finset.sum_div]
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero,if_false,if_true,cell,dampedSiteCell]
    ring
  rw [Finset.sum_comm]
  simp_rw [col]
  rw [show (1025:ℕ)=1024+1 by decide,Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero,if_false,eq_self,if_true,Nat.cast_zero,zero_div,Nat.cast_add_one,finiteMesh]
  dsimp only [cell]
  rw [←Finset.sum_div,←Finset.mul_sum]
  ring

abbrev printedLaw (r : Trial) (hr : r∈trials) := TrialLaw.law r (TrialLaw.valid_printed r hr)
abbrev printedWarnings (r : Trial) (hr : r∈trials) (hk : 1<r.k) :=
  productLaw (r.k-1) (by omega) (printedLaw r hr)
abbrev marksFor (r : Trial) := makeMarks (trialProducts r (r.k-1))

private theorem row_contains (r : Trial) (hr : r∈trials) (hk : 1<r.k) (n : ℕ)
    {rate ey2 : I} (ρ : ℝ≥0) (rt : rate.Contains (ρ:ℝ))
    (c2 : ey2.Contains (∫ p,(SurveyPropagation.logCost p)^2 ∂(printedWarnings r hr hk:Measure Message)))
    (good : (row (marksFor r) rate ey2 n).2=true) :
    (row (marksFor r) rate ey2 n).1.Contains (∑ j ∈ Finset.range 1025,siteValue ρ (printedWarnings r hr hk) n j) := by
  let ms := marksFor r
  let c := columns ms n
  let psi := c.map (damp rate)
  have sizeC : c.size=1025 := by
    rw [show c=markColumns ms n from same_columns ms n]
    unfold markColumns sumColumns
    apply bounded_range _ (fun _ (a : Array I) => a.size=1025) _ _ (by simp)
    intro i hi a h
    apply bounded_range _ (fun _ (b : Array I) => b.size=1025) _ _ h
    intro j hj b hb; simpa using hb
  have size : psi.size=1025 := by simp [psi,sizeC]
  apply packed_sum
  intro j hj
  have ix : j<c.size := by omega
  have ip : j<psi.size := by omega
  have look : psi[j]! = columnDamping rate (markColumns ms n)[j]! := by
    have hh : psi[j]! = damp rate (getElem! c j) := by simp [psi,getElem!_pos,ix]
    simpa only [c,same_columns] using! hh
  have okPsi : ok psi[j]! = true := by
    change psi.all ok=true at good
    simpa [getElem!_pos,ip] using Array.all_eq_true.mp good j ip
  rw [look] at okPsi
  change (nodeValue rate ey2 psi[j]! n j).Contains _
  rw [look]
  exact node_value ρ _ n j (by omega) rt c2 (printed_damping r hr hk n j (by omega) rt okPsi)

theorem retained_contains (r : Trial) (hr : r∈trials) (hk : 2<r.k)
    {t : I} (α : ℝ≥0) (ht : t.Contains (α:ℝ)) (N : ℕ) (good : (retained r t N).2=true) :
    let x := printedLaw r hr
    let ρ := countRate r.k α
    let w := printedWarnings r hr (by omega)
    (retained r t N).1.Contains (finiteSite ρ w N 1024 16 -
      ((r.k-1:ℕ):ℝ)*(α:ℝ)*(∫ p,SurveyPropagation.logCost p ∂(productLaw r.k (by omega) x:Measure Message))) := by
  let ρ := countRate r.k α
  let w := printedWarnings r hr (by omega)
  let rate := overNat (scale t r.k) 2
  have rt : rate.Contains (ρ:ℝ) := by
    have h := I.contains_overNat (I.contains_scale ht r.k) (by decide : 0<2)
    simpa [ρ,countRate,mul_comm] using h
  obtain ⟨cost,cost2,clause⟩ := printed_log_costs r hr (by omega)
  let inv := trialProducts r (r.k-1)
  let ey2 := expectation inv fun p => powI (logCost p) 2
  let rows := Array.ofFn fun i : Fin (N+1) => row (marksFor r) rate ey2 i.val
  change rows.all (·.2)=true at good
  have value (n : ℕ) (lt : n<N+1) : rows[n]!.1.Contains (∑ j ∈ Finset.range 1025,siteValue ρ w n j) := by
    have ix : n<rows.size := by simpa [rows] using lt
    have entry : rows[n]! = row (marksFor r) rate ey2 n := by simp [rows,getElem!_pos,lt]
    have okRow : rows[n]!.2=true := by simpa [getElem!_pos,ix] using Array.all_eq_true.mp good n ix
    rw [entry] at okRow ⊢
    exact row_contains r hr (by omega) n ρ rt cost2 okRow
  have sums := packed_sum _ _ _ value
  rw [node_sum_eq_mesh] at sums
  have ln : ln2.Contains (Real.log 2) := I.contains_logUnit (by simpa using I.contains_whole 2)
    (by change 0≤2*unit; exact mul_nonneg (by decide) I.int_unit_pos.le) (by norm_num) constants_valid.1
  have base := I.contains_sub (I.contains_sub (I.contains_mul rt cost) ln)
    (I.contains_mul (I.contains_scale ht (r.k-1)) clause)
  convert! I.contains_add base sums using 1
  dsimp only [finiteSite,w,ρ,printedWarnings,printedLaw]; ring

end SPA.SiteQuadrature
