module
public import SPAnalysis.ThreeRawSum
import all SPAnalysis.ThreeRawSum
public import SPAnalysis.ThreeGridError
import all SPAnalysis.ThreeGridError
public import SPAnalysis.ThreeRadius
import all SPAnalysis.ThreeRadius
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
namespace SPA.ThreeLeft
open SiteQuadrature MomentQuadrature
set_option maxRecDepth 12000
set_option exponentiation.threshold 512
attribute [local irreducible] data rawImage

private theorem harmonic_lookup (N : ℕ) : (harmonicArray N : Array I).size=N+1 ∧
    ∀ i ≤ N,(harmonicArray N : Array I)[i]! = MomentQuadrature.harmonic i := by
  let P (j : ℕ) (a : Array I) := a.size=j+1 ∧ ∀ i ≤ j,a[i]! = MomentQuadrature.harmonic i
  apply bounded_range N P _ #[zero] ⟨rfl,by simp [MomentQuadrature.harmonic]⟩
  intro j _ a ha
  let z := add a.back! (rat 1 ((j+1:ℕ):ℤ))
  have last : a.back! = MomentQuadrature.harmonic j := by
    change a[a.size-1]! = MomentQuadrature.harmonic j
    simpa only [ha.1,Nat.add_sub_cancel] using ha.2 j le_rfl
  refine ⟨by simpa using ha.1,?_⟩
  intro i hi
  have newI : i<(a.push z).size := by simp [ha.1]; omega
  rw [getElem!_pos _ i newI]
  by_cases old : i≤j
  · have ix : i<a.size := by omega
    rw [Array.getElem_push_lt ix,←getElem!_pos a i ix]; exact ha.2 i old
  · have ix : i=a.size := by omega
    subst i
    rw [Array.getElem_push_eq,last,ha.1]; rfl

private theorem origin_value (i : ℕ) : momentValue rate warnings i 0 0 =
    -(∑ l ∈ Finset.range i,((l:ℝ)+1)⁻¹)/Real.pi/32 := by
  have kernel : density 2 0=1/Real.pi := by
    have hn : node 2 0=1 := by apply Complex.ext <;> norm_num [node]
    simp [density,hn,Complex.Gamma_one,Nat.factorial,div_eq_mul_inv]
  have hp : damping rate warnings 0 0=1 := by simp [damping_at_zero]
  simp only [momentValue,Nat.cast_zero,zero_div,continuousMomentMode,(zero_polynomial_at_origin i).1,
    kernel,Nat.cast_add_one,hp,mul_one,if_true]
  field_simp; ring

theorem trial_field :
    (rate:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(warnings:Measure Message))≤8/5 :=
  real_field_bound row3 (by simp [trials]) (by decide) rate_box tests.2.2.1

theorem images_contain (i : ℕ) (hi : i<R) :
    (images data)[i]!.Contains (SurveyPropagation.moment (update 3 (by decide) alpha trial) (i+1)) := by
  let act := SurveyPropagation.moment (update 3 (by decide) alpha trial) (i+1)
  let center := 1/2+approxSum i+momentValue rate warnings i 0 0
  have raw := raw_contains hi
  let b := rawImage[i]!
  have gpos : 0<G := by decide
  have coarse : (⟨b.lo/G,ceilDiv b.hi G⟩:I).Contains (approxSum i) := by
    have gpr : 0<(G:ℝ) := by exact_mod_cast gpos
    have lo := div_le_div_of_nonneg_right (I.ediv_real_le b.lo G gpos) I.unit_pos.le
    have up := div_le_div_of_nonneg_right (I.real_le_ceilDiv b.hi G gpos) I.unit_pos.le
    constructor
    · apply lo.trans; rw [div_right_comm,div_le_iff₀ gpr]; exact raw.1
    · apply le_trans _ up; rw [div_right_comm,le_div_iff₀ gpr]; exact raw.2
  have half : (rat 1 2).Contains (1/2:ℝ) := by simpa using I.contains_rat 1 2 (by decide)
  have ha := harmonic_contains i
  rw [←(harmonic_lookup R).2 i hi.le] at ha
  have hz := I.contains_overNat (I.contains_divPos ha I.contains_pi constants_valid.2.2) (by decide : 0<32)
  have cen := I.contains_sub (I.contains_add half coarse) hz
  have cz : 1/2+approxSum i-(∑ l ∈ Finset.range i,((l:ℝ)+1)⁻¹)/Real.pi/32=center := by
    dsimp only [center]; rw [origin_value]; ring
  rw [show ((32:ℕ):ℝ)=32 by norm_num,cz] at cen
  let u := damping rate warnings 32 0
  have last : data[32]!.1[0]!.Contains u := by simpa [u] using (sample (n:=32) (j:=0) (by decide) (by decide)).1
  have rb : radiusBox.Contains (4*u/2^16+(1/10^10+(33*1025:ℝ)/tolerance)) := by
    have a := I.contains_overNat (I.contains_scale last 4) (by decide : 0<2^16)
    have q := I.contains_add a (I.contains_add (I.contains_rat 1 (10^10) (by decide))
      (I.contains_rat (33*1025) tolerance (by decide)))
    convert! q using 1; push_cast; ring
  have hw := finiteInverse_productLaw 2 (by decide) trial (TrialLaw.finite row3 (TrialLaw.valid_printed _ (by simp [trials])))
  have grid := refined_moment_error 3 (by decide) alpha trial i hi hw trial_field
  change |act-(1/2+finiteMesh (dampedMomentCell rate warnings i 32) 16 1024)|≤4*u/2^16+1/10^10 at grid
  rw [←exact_sum_mesh,←add_assoc] at grid
  have delta := rounded_sum_error hi
  have err : |act-center|≤radiusBox.upper := by
    apply le_trans _ rb.2
    obtain ⟨l,r⟩ := abs_le.mp grid
    obtain ⟨x,y⟩ := abs_le.mp delta
    dsimp only [center]; apply abs_le.mpr; constructor <;> linarith only [l,r,x,y]
  have sym : (symmetric radiusBox).Contains (act-center) := by
    simp only [symmetric,I.valid_of_contains rb,decide_eq_true radius_nonneg,Bool.and_self,if_true]
    exact ⟨by simpa only [I.lower,I.upper,Int.cast_neg,neg_div] using (abs_le.mp err).1,(abs_le.mp err).2⟩
  have z := I.contains_add cen sym
  rw [show center+(act-center)=act by ring] at z
  have up : act≤1 := by simpa [SurveyPropagation.moment] using! moment_antitone (update 3 (by decide) alpha trial) (Nat.zero_le (i+1))
  have full := I.contains_cap z 0 unit (by simpa using moment_nonneg (update 3 (by decide) alpha trial) (i+1))
    (by simpa only [div_self I.unit_pos.ne'] using up)
  unfold images
  rw [getElem!_pos _ i (by simpa using hi),Array.getElem_ofFn]
  simpa only [b,rawImage,radiusBox,act,reconstructed] using full

end SPA.ThreeLeft
