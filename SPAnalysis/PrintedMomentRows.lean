module
public import SPAnalysis.MomentQuadratureNodes
import all SPAnalysis.MomentQuadratureNodes
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.MomentQuadrature
open SiteQuadrature
set_option maxRecDepth 8000

def allRows (r : Trial) (t : I) (R : ℕ) := Array.ofFn fun n : Fin 25 =>
  momentRow (marksFor r) (overNat (scale t r.k) 2) n.val R

private theorem get_ofFn {α : Type} [Inhabited α] {R i : ℕ} (f : Fin R → α) (hi : i<R) :
    (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by simp [getElem!_pos,hi]

theorem column_samples (r : Trial) (hr : r∈trials) (hk : 2<r.k) (n : ℕ) {rate : I} (ρ : ℝ≥0)
    (rt : rate.Contains (ρ:ℝ)) (good : ((columns (marksFor r) n).map (damp rate)).all ok=true) :
    ∀ j < 1025,((columns (marksFor r) n).map (damp rate))[j]!.Contains
      (damping ρ (printedWarnings r hr (by omega)) n ((j:ℝ)/16)) := by
  let ms := marksFor r
  let c := columns ms n
  let psi := c.map (damp rate)
  let w := printedWarnings r hr (by omega)
  have sizeC : c.size=1025 := by
    rw [show c=markColumns ms n from same_columns ms n]
    unfold markColumns sumColumns
    apply bounded_range _ (fun _ (a : Array I) => a.size=1025) _ _ (by simp)
    intro i hi a h
    apply bounded_range _ (fun _ (b : Array I) => b.size=1025) _ _ h
    intro j hj b hb; simpa using hb
  have size : psi.size=1025 := by simp [psi,sizeC]
  intro j hj
  have ix : j<c.size := by omega
  have ip : j<psi.size := by omega
  have look : psi[j]! = columnDamping rate (markColumns ms n)[j]! := by
    have h : psi[j]! = damp rate (getElem! c j) := by simp [psi,getElem!_pos,ix]
    simpa only [c,same_columns] using! h
  have okPsi : ok psi[j]! = true := by
    change psi.all ok=true at good
    simpa [getElem!_pos,ip] using Array.all_eq_true.mp good j ip
  rw [look] at okPsi ⊢
  exact printed_damping r hr (by omega) n j (by omega) rt okPsi

theorem row_moments (r : Trial) (hr : r∈trials) (hk : 2<r.k) (n R : ℕ)
    {rate : I} (ρ : ℝ≥0) (rt : rate.Contains (ρ:ℝ))
    (good : (momentRow (marksFor r) rate n R).valid=true) :
    let w := printedWarnings r hr (by omega)
    let b := momentRow (marksFor r) rate n R
    b.atZero.Contains (damping ρ w n 0) ∧
      ∀ i<R,b.values[i]!.Contains (∑ j ∈ Finset.range 1025,momentValue ρ w i n j) := by
  let ms := marksFor r
  let psi := (columns ms n).map (damp rate)
  let w := printedWarnings r hr (by omega)
  have sample := column_samples r hr hk n ρ rt good
  constructor
  · simpa only [Nat.cast_zero,zero_div] using! sample 0 (by decide)
  · intro i hi
    let cells := Array.ofFn fun j : Fin 1025 => nodeMoments n j.val R psi[j.val]!
    change (Array.ofFn (fun h : Fin R => sum 1025 fun j => (cells[j]!)[h.val]!))[i]!.Contains _
    rw [get_ofFn _ hi]
    apply packed_sum
    intro j hj
    have cell : cells[j]! = nodeMoments n j R psi[j]! := by simp [cells,getElem!_pos,hj]
    rw [cell]
    exact node_moments ρ w n j R i hi (by omega) (sample j hj)

attribute [local irreducible] allRows momentRow

theorem zero_column (r : Trial) (hr : r∈trials) (hk : 2<r.k) (t : I) (R n : ℕ) (hn : n<25)
    (ρ : ℝ≥0) (rt : (overNat (scale t r.k) 2).Contains (ρ:ℝ))
    (good : (allRows r t R).all (·.valid)=true) :
    (allRows r t R)[n]!.atZero.Contains (damping ρ (printedWarnings r hr (by omega)) n 0) := by
  let rows := allRows r t R
  have ix : n<rows.size := by simpa [rows,allRows] using hn
  have entry : rows[n]! = momentRow (marksFor r) (overNat (scale t r.k) 2) n R := by
    simp [rows,allRows,getElem!_pos,hn]
  have valid : rows[n]!.valid=true := by
    rw [getElem!_pos rows n ix]
    exact Array.all_eq_true.mp (show rows.all (·.valid)=true from good) n ix
  change rows[n]!.atZero.Contains _
  rw [entry] at valid ⊢
  exact (row_moments r hr hk n R ρ rt valid).1

set_option maxHeartbeats 800000 in
theorem printed_updated_moments (r : Trial) (hr : r∈trials) (hk : 2<r.k) (α : ℝ≥0) {t : I}
    (ht : t.Contains (α:ℝ)) (R : ℕ) (small : R≤256) (good : (allRows r t R).all (·.valid)=true)
    (field : (countRate r.k α:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(printedWarnings r hr (by omega):Measure Message))≤8/5)
    (radius : 0≤(add (overNat (scale (allRows r t R)[24]!.atZero 4) (2^12)) (rat 1 (10^15))).lo) :
    let y := update r.k hk α (printedLaw r hr)
    ∀ i<R,(updated (allRows r t R) R)[i]!.Contains (SurveyPropagation.moment y (i+1)) := by
  let ρ := countRate r.k α
  let w := printedWarnings r hr (by omega)
  let rate := overNat (scale t r.k) 2
  let rows := allRows r t R
  let err := add (overNat (scale rows[24]!.atZero 4) (2^12)) (rat 1 (10^15))
  have rt : rate.Contains (ρ:ℝ) := by
    simpa [rate,ρ,countRate,mul_comm] using I.contains_overNat (I.contains_scale ht r.k) (by decide : 0<2)
  have each (n : ℕ) (hn : n<25) : rows[n]!.atZero.Contains (damping ρ w n 0) ∧
      ∀ i<R,rows[n]!.values[i]!.Contains (∑ j ∈ Finset.range 1025,momentValue ρ w i n j) := by
    have entry : rows[n]! = momentRow (marksFor r) rate n R := by simp [rows,allRows,getElem!_pos,hn,rate]
    have ix : n<rows.size := by simpa [rows,allRows] using hn
    have pass : rows[n]!.valid=true := by
      rw [getElem!_pos rows n ix]
      exact Array.all_eq_true.mp (show rows.all (·.valid)=true from good) n ix
    rw [entry] at pass ⊢
    exact row_moments r hr hk n R ρ rt pass
  have tiny : (rat 1 (10^15)).Contains (1/10^15:ℝ) := by
    convert! I.contains_rat 1 (1000000000000000:ℤ) (by decide) using 2 <;> norm_num
  have herr : err.Contains (4*damping ρ w 24 0/2^12+1/10^15) := by
    have h := I.contains_add (I.contains_overNat (I.contains_scale (each 24 (by decide)).1 4)
      (by decide : 0<2^12)) tiny
    convert! h using 1; push_cast; ring
  dsimp only
  intro i hi
  let finite := 1/2+finiteMesh (dampedMomentCell ρ w i 24) 16 1024
  let actual := SurveyPropagation.moment (update r.k hk α (printedLaw r hr)) (i+1)
  have hw := finiteInverse_productLaw (r.k-1) (by omega) (printedLaw r hr) (TrialLaw.finite r (TrialLaw.valid_printed r hr))
  have error : |actual-finite|≤err.upper := (printed_moment_error r.k hk α (printedLaw r hr) i (by omega) hw field).trans herr.2
  have symm : (symmetric err).Contains (actual-finite) := by
    have er : 0≤err.lo := radius
    simp only [symmetric,I.valid_of_contains herr,decide_eq_true er,Bool.and_self,if_true]
    obtain ⟨lo,up⟩ := abs_le.mp error
    exact ⟨by simpa only [I.lower,I.upper,Int.cast_neg,neg_div] using lo,up⟩
  have boxes := packed_sum 25 (fun n => rows[n]!.values[i]!) _ (fun n hn => (each n hn).2 i hi)
  rw [show (25:ℕ)=24+1 by decide,moment_sum_eq_mesh] at boxes
  have half : (rat 1 2).Contains (1/2:ℝ) := by simpa using I.contains_rat 1 2 (by decide)
  change (updated rows R)[i]!.Contains actual
  unfold updated
  rw [get_ofFn _ hi]
  have z := I.contains_add (I.contains_add half boxes) symm
  rw [←show finite+(actual-finite)=actual by ring]
  exact z

end SPA.MomentQuadrature
