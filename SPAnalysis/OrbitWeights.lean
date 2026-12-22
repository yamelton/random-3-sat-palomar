module
public import CertifiedDecision
public import SPAnalysis.OrbitBasis
import all SPAnalysis.OrbitBasis
public meta import SPAnalysis.OrbitBasis
public import SPAnalysis.OrbitMeshTail
import all SPAnalysis.OrbitMeshTail
public meta import SPAnalysis.OrbitMeshTail
@[expose] public section


noncomputable section
open SurveyPropagation SurveyPropagation.Fourier Finset
namespace SPA.Global.Reference
open ThreeBox
set_option maxRecDepth 8000

theorem order_range : ∀ r : Fin 64,1≤orders[r.val]! ∧ orders[r.val]!≤256 := by record_decision

def actualW (n j r : ℕ) := (orders[r]!:ℝ)*continuousMomentMode (orders[r]!-1) n ((j:ℝ)/8)/(if j=0 then 32 else 16)
def weightMatrix (j r : ℕ) := actualW (j/65) (j%65) r

theorem weight_data (n j r : ℕ) (hj : j≤512) (hr : r < 64) :
    (orbitWeight n j (coefficientRow n j 256) r).Contains (actualW n j r) := by
  let h := orders[r]!
  let t := (j:ℝ)/8
  have hpos : 1≤h := (order_range ⟨r,hr⟩).1
  have hhi : h≤256 := (order_range ⟨r,hr⟩).2
  have idh : (((h-1:ℕ):ℝ)+1)=(h:ℝ) := by exact_mod_cast Nat.sub_add_cancel hpos
  by_cases orig : n=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := orig
    simp only [orbitWeight,Bool.and_eq_true,decide_eq_true_eq,eq_self,true_and,if_true]
    have ker : density 2 0=1/Real.pi := by
      have nn : Fourier.node 2 0=1 := by apply Complex.ext <;> norm_num [Fourier.node]
      simp [density,nn,Complex.Gamma_one,Nat.factorial,div_eq_mul_inv]
    have bound := I.contains_neg (I.contains_divPos (I.contains_overNat (MomentQuadrature.harmonic_contains (h-1)) (by decide : 0<16))
      I.contains_pi (by record_decision : 0<SPA.pi.lo))
    have formula (r : ℕ) : ((r:ℝ)+1)*continuousMomentMode r 0 0/32 =
        -((∑ l ∈ range r,((l:ℝ)+1)⁻¹)/16/Real.pi) := by
      simp only [continuousMomentMode,if_true,(zero_polynomial_at_origin r).1,ker]; field_simp; ring
    simp only [actualW,Nat.cast_zero,zero_div,if_true]
    change I.Contains _ ((h:ℝ)*continuousMomentMode (h-1) 0 0/32)
    rw [←idh,formula]; exact bound
  · let den := if j=0 then 32 else 16
    have dp : 0<den := by dsimp [den]; split <;> decide
    have dc : (den:ℝ)=(if j=0 then 32 else 16) := by dsimp [den]; split <;> norm_num
    have live : 0<n ∨ 0<2*j := by omega
    have wh := SiteQuadrature.weight_contains n (2*j) (by omega) live
    have tEq : ((2*j:ℕ):ℝ)/16=t := by dsimp [t]; push_cast; ring
    rw [tEq] at wh
    have c := (coeff_row n j 256).2 h hhi
    have mode : continuousMomentMode (h-1) n t=signedCoefficient (h-1) (n,t) := by
      by_cases z : n=0
      · exact mode_value (div_ne_zero (by exact_mod_cast (by omega : j≠0)) (by norm_num)) _ _
      · simp [continuousMomentMode,z]
    simp only [orbitWeight,Bool.and_eq_true,decide_eq_true_eq,if_neg orig]
    have v := I.contains_mul (I.contains_overNat wh dp) (I.contains_scale c.1 h)
    convert v using 1
    change (h:ℝ)*continuousMomentMode (h-1) n t/_=_
    rw [mode,signedCoefficient,show h-1+1=h by omega,dc]
    ring

theorem weight_entries (j r : ℕ) (hj : j < 1235) (hr : r < 64) :
    (refW j r).Contains (weightMatrix j r) := by
  have ix {X : Type} [Inhabited X] {N : ℕ} (f : Fin N → X) (i : ℕ) (hi : i < N) :
      (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by rw [getElem!_pos (Array.ofFn f) i (by simpa using hi),Array.getElem_ofFn]
  simp only [refW,nodes,ix _ _ hj,node,ix _ _ hr]
  exact weight_data _ _ _ (by omega) hr

theorem weighted_band {v : I} {a s : ℝ} (ha : v.Contains a) (hs : 0≤ s) (hu : s≤1) :
    (signedBand v).Contains (a*s) := by
  simp only [signedBand,I.Contains,I.lower,I.upper,Int.cast_min,Int.cast_max,Int.cast_zero,
    ←min_div_div_right I.unit_pos.le,←max_div_div_right I.unit_pos.le,zero_div]
  rcases le_total a 0 with h|h
  · refine ⟨(min_le_right _ _).trans (ha.1.trans ?_), (mul_nonpos_of_nonpos_of_nonneg h hs).trans (le_max_left _ _)⟩
    simpa using mul_le_mul_of_nonpos_left hu h
  · refine ⟨(min_le_left _ _).trans (mul_nonneg h hs),?_⟩
    exact (mul_le_of_le_one_right h hu).trans (ha.2.trans (le_max_right _ _))

theorem high_band (n r : ℕ) (hr : r < 64) (s : ℕ → ℝ) (s0 : ∀ j,0≤ s j) (s1 : ∀ j,s j≤1) :
    (highRow n)[r]!.Contains (∑ j ∈ range 448,actualW n (j+65) r*s j) := by
  have idx {X : Type} [Inhabited X] {N : ℕ} (f : Fin N → X) (i : ℕ) (hi : i < N) :
      (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by rw [getElem!_pos (Array.ofFn f) i (by simpa using hi),Array.getElem_ofFn]
  rw [highRow,idx _ _ hr]
  apply SiteQuadrature.packed_sum
  intro j hj
  rw [idx _ _ hj,idx _ _ hr]
  exact weighted_band (weight_data n (j+65) r (by omega) hr) (s0 _) (s1 _)

end SPA.Global.Reference
