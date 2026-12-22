module
public import CertifiedDecision
public import SPAnalysis.CommonResidual
import all SPAnalysis.CommonResidual
public meta import SPAnalysis.CommonResidual
public import SPAnalysis.RetainedTrialScore
import all SPAnalysis.RetainedTrialScore
public meta import SPAnalysis.RetainedTrialScore
public import EndpointAudit.MomentQuadrature
import all EndpointAudit.MomentQuadrature
public meta import EndpointAudit.MomentQuadrature
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation
open scoped NNReal
namespace SPA.MomentQuadrature
open SiteQuadrature
set_option maxRecDepth 8000
attribute [local irreducible] Global.boundsFive

def rationalFactor (k : ℕ) : ℚ :=
  if k=5 then 99/100 else
  let p := (1/2:ℚ)^k
  let eps := (121/100:ℚ)*k*p
  let z := 2*p
  let w := fun h : ℕ => ((1/2:ℚ)^h+eps*(1/2-(1/2:ℚ)^h))^(k-2)
  let a := (347/1000:ℚ)*k*((k:ℚ)-1)*2^k
  a*(w 4+max ((z/2+z^2)*w 1) ((1/8+z/2)*(w 2+3*w 3/2)+z^2*w 2))

private theorem cast_factor (k : ℕ) : ((rationalFactor k:ℚ):ℝ)=residualFactor k := by
  by_cases e : k=5
  · simp [e,rationalFactor,residualFactor]
  · simp only [rationalFactor,residualFactor,if_neg e,Common.factor,Common.amplitude,Common.z,
      Common.weight,Common.b,Common.epsilon,Common.p]
    push_cast; rfl

private def factorOK (k : ℕ) : Bool :=
  let x := qBound k
  let q := rationalFactor k
  decide ((x.lo:ℚ)/(unit:ℚ)≤q ∧ q≤(x.hi:ℚ)/(unit:ℚ))

private theorem checked_factors : ([5,6,7,8,9,10].all factorOK)=true := by record_decision

theorem printed_factor {k : ℕ} (lo : 5≤k) (hi : k≤10) : (qBound k).Contains (residualFactor k) := by
  have mem : k∈[5,6,7,8,9,10] := by interval_cases k <;> decide
  have pass := List.all_eq_true.mp checked_factors k mem
  have cap : ((qBound k).lo:ℚ)/(unit:ℚ)≤rationalFactor k ∧ rationalFactor k≤((qBound k).hi:ℚ)/(unit:ℚ) :=
    of_decide_eq_true pass
  rw [←cast_factor]; constructor
  · change ((qBound k).lo:ℝ)/(unit:ℝ)≤_; exact_mod_cast cap.1
  · change _≤((qBound k).hi:ℝ)/(unit:ℝ); exact_mod_cast cap.2

theorem trial_moment (r : Trial) (hr : r∈trials) (h : ℕ) :
    (moment (atoms r) h).Contains (SurveyPropagation.moment (printedLaw r hr) h) := by
  rw [←original_atom_moment r (TrialLaw.valid_printed r hr)]
  exact contains_average (atoms_represent r (TrialLaw.valid_printed r hr)) _ _ fun _ _ _ _ p => I.contains_powI p h

def headCeiling (k j : ℕ) : ℝ :=
  if k=5 then Global.fiveUpper j else Common.b k (j+1)

theorem head_dominates (k j : ℕ) : residualCap k j≤headCeiling k j := by
  by_cases h : k=5
  · simp [residualCap,headCeiling,h]
  · simp only [residualCap,headCeiling,if_neg h]; exact min_le_left _ _

theorem head_contains (k j : ℕ) :
    (momentCeiling k (j+1)).Contains (headCeiling k j) := by
  by_cases five : k=5
  · subst k
    obtain ⟨inp⟩ := Global.five_moment_input initial (Common.initial_mem 5)
    by_cases hi : j<Global.headSize
    · have valid := I.valid_of_contains (inp.head j hi).2.1
      simp only [headCeiling,momentCeiling,Global.fiveUpper,Global.inputUpper,Nat.add_sub_cancel,
        if_true,if_pos hi,ThreeBox.upperPt,valid,I.Contains,I.lower,I.upper,le_refl,and_self]
    · simp only [headCeiling,momentCeiling,Global.fiveUpper,Global.inputUpper,Nat.add_sub_cancel,if_neg hi,if_true]
      convert I.contains_rat 7 (8*((j:ℤ)+1)) (by positivity) using 1 <;> push_cast <;> field_simp <;> ring
  · let e := rat (121*k) (100*2^k)
    have eps : e.Contains (Common.epsilon k) := by
      have v := I.contains_rat (121*(k:ℤ)) (100*2^k) (by positivity)
      convert v using 1
      dsimp [Common.epsilon,Common.p]; push_cast; simp only [div_pow,one_pow]; ring
    have oo : one.Contains 1 := by simpa [one] using I.contains_whole 1
    have val := I.contains_add (I.contains_overNat eps (by decide : 0<2))
      (I.contains_overNat (I.contains_sub oo eps) (by positivity : 0<2^(j+1)))
    simp only [momentCeiling,headCeiling,if_neg five]
    convert val using 1
    simp only [Common.b,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]; ring

private theorem five_head_tail_check :
    (List.range Global.headSize).all (fun i => Global.boundsFive.upper[i]!.hi*((i+1:Nat):Int) ≤ unit)
      =true := by record_decision

theorem residual_cap_nonneg (k j : ℕ) : 0≤residualCap k j := by
  by_cases eqn : k=5
  · simp only [residualCap,if_pos eqn]; exact (Global.five_upper_pos j).le
  · simp only [residualCap,if_neg eqn]; exact (Common.cap_positive ..).le

theorem residual_cap_tail (k j : ℕ) : residualCap k j≤1/((j:ℝ)+1) := by
  by_cases eqn : k=5
  · simp only [residualCap,if_pos eqn,Global.fiveUpper,Global.inputUpper]
    by_cases h : j<Global.headSize
    · rw [if_pos h]
      have val : Global.boundsFive.upper[j]!.hi*((j+1:ℕ):ℤ)≤unit :=
        of_decide_eq_true (List.all_eq_true.mp five_head_tail_check j (List.mem_range.mpr h))
      have vr : (Global.boundsFive.upper[j]!.hi:ℝ)*((j:ℝ)+1)≤(unit:ℝ) := by exact_mod_cast val
      rw [I.upper,div_le_div_iff₀ I.unit_pos (by positivity)]; linarith only [vr]
    · rw [if_neg h]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; linarith
  · simp only [residualCap,if_neg eqn]; exact min_le_right _ _

end SPA.MomentQuadrature
