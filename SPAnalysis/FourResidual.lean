module
public import SPAnalysis.SmallContraction
import all SPAnalysis.SmallContraction
public import SPAnalysis.FourLeftCheck
import all SPAnalysis.FourLeftCheck
public import SPAnalysis.CheckedResidual
import all SPAnalysis.CheckedResidual
@[expose] public section


noncomputable section
open Set SurveyPropagation
namespace SPA.MomentQuadrature
open SiteQuadrature Global
set_option maxRecDepth 10000
attribute [local irreducible] fourBounds panelBounds

abbrev fourPanel : Fin (panelCount 4) := ⟨6,by decide⟩
theorem four_trial_member : printedLaw row4 (by simp [trials]) ∈ TrialLaw.smallCarrier 4 fourPanel (groupCap 4:ℝ) := by
  simpa only [groupCap,show (4:ℕ)≠3 by decide,if_false,Rat.cast_ofNat] using TrialLaw.printed_four_mem.mem_carrier

set_option maxHeartbeats 3000000 in
theorem four_checked_residual (z : SurveyPropagation.Law) (y : Array I)
    (images : ∀ j < headSize,y[j]!.Contains (SurveyPropagation.moment z (j+1))) :
    let x := printedLaw row4 (by simp [trials])
    ∃ d : ℝ,(fourResidual y).Contains d ∧ squaredDistance (panelWeight 4 6) z x≤d := by
  let x := printedLaw row4 (by simp [trials])
  let R := headSize
  have hk : 4=3 ∨ 4=4 := Or.inr rfl
  have eb := groupBox_present hk fourPanel
  obtain ⟨inp⟩ := small_moment_input hk fourPanel eb four_trial_member
  let diff (j : ℕ) := SurveyPropagation.moment z (j+1)-SurveyPropagation.moment x (j+1)
  let head (j : ℕ) := (panelUpper 4 6 j)^2*(diff j)^2/((j:ℝ)+1)
  let v := max (SurveyPropagation.moment z R) (SurveyPropagation.moment x (R+1))
  have eqb : fourBounds=panelBounds 4 6 := by unfold fourBounds panelBounds; rfl
  have headBox : (sum R fun j =>
      let e := sub y[j]! (moment (atoms row4) (j+1))
      overNat (mul (powI (ThreeBox.upperPt fourBounds.upper[j]!) 2) (mul e e)) (j+1)).Contains
      (∑ j ∈ Finset.range R,head j) := by
    apply packed_sum
    intro j hj
    have good := I.valid_of_contains (inp.head j hj).2.1
    have p : (ThreeBox.upperPt fourBounds.upper[j]!).Contains (panelUpper 4 6 j) := by
      rw [eqb,panelUpper,inputUpper,if_pos hj,ThreeBox.upperPt,if_pos good]
      exact ⟨le_rfl,le_rfl⟩
    have d := I.contains_sub (images j hj) (trial_moment row4 (by simp [trials]) (j+1))
    simpa only [head,diff,x,Nat.cast_add_one,sq] using
      I.contains_overNat (I.contains_mul (I.contains_powI p 2) (I.contains_mul d d)) (Nat.zero_lt_succ j)
  have pr : 0<R := by decide
  have last := images (R-1) (by omega)
  rw [Nat.sub_add_cancel pr] at last
  have up : SurveyPropagation.moment z R≤1 := by
    simpa [SurveyPropagation.moment] using moment_antitone z (Nat.zero_le R)
  have clipped := I.contains_cap last 0 unit (by simpa using moment_nonneg z R)
    (by simpa only [div_self I.unit_pos.ne'] using up)
  have vb := I.contains_maxI clipped (trial_moment row4 (by simp [trials]) (R+1))
  have tail := I.contains_overNat (I.contains_mul (I.contains_mul vb vb)
    (I.contains_powI (I.contains_rat 2 (R:ℤ) (by exact_mod_cast pr)) 2)) (by decide : 0<2)
  let d := (∑ j ∈ Finset.range R,head j)+v^2*(2/(R:ℝ))^2/2
  refine ⟨d,?_,?_⟩
  · simpa only [fourResidual,d,v,R,x,pow_two,Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat] using I.contains_add headBox tail
  · have c (j : ℕ) (rj : R≤j) : panelUpper 4 6 j≤2/((j:ℝ)+1) := by
      rw [panelUpper,inputUpper,if_neg (Nat.not_lt.mpr rj)]
      norm_num [groupCap]; apply le_of_eq; field_simp; ring
    have dist := distance_head_tail_scaled z x 2 R (by decide) pr (panelUpper 4 6)
      (fun j => (panel_upper_positive hk fourPanel j).le) (by norm_num : (0:ℝ)<2) c v (le_max_left ..) (le_max_right ..)
    refine dist.trans_eq ?_
    dsimp only [d]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    dsimp only [head,diff]; ring

end SPA.MomentQuadrature
