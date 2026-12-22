module
public import SPAnalysis.ThreeImages
import all SPAnalysis.ThreeImages
public import SPAnalysis.SmallContraction
import all SPAnalysis.SmallContraction
public import SPAnalysis.CheckedResidual
import all SPAnalysis.CheckedResidual
@[expose] public section


noncomputable section
open SurveyPropagation
namespace SPA.ThreeLeft
open Global SiteQuadrature MomentQuadrature
set_option maxRecDepth 10000
attribute [local irreducible] panelBounds panel data images

abbrev threePanel : Fin (panelCount 3) := ⟨33,by decide⟩
theorem three_trial_member : trial ∈ TrialLaw.smallCarrier 3 threePanel (groupCap 3:ℝ) := by
  simpa only [groupCap,if_true,Rat.cast_div,Rat.cast_ofNat] using! TrialLaw.printed_three_mem.mem_carrier

theorem cap_real (j : ℕ) (hj : headSize≤j) : panelUpper 3 33 j = (11/6)/((j:ℝ)+1) := by
  rw [panelUpper,inputUpper,if_neg (Nat.not_lt.mpr hj)]
  norm_num [groupCap]; field_simp; ring

theorem three_checked_residual :
    let z := update 3 (by decide) alpha trial
    ∃ d : ℝ,(ThreeLeft.residual (images data)).Contains d ∧ squaredDistance (panelWeight 3 33) z trial≤d := by
  let z := update 3 (by decide) alpha trial
  let y := images data
  let diff (j : ℕ) := SurveyPropagation.moment z (j+1)-SurveyPropagation.moment trial (j+1)
  let head (j : ℕ) := panelUpper 3 33 j*(diff j)^2/((j:ℝ)+1)
  let v := max (SurveyPropagation.moment z R) (SurveyPropagation.moment trial (R+1))
  have hk : 3=3 ∨ 3=4 := Or.inl rfl
  obtain ⟨inp⟩ := small_moment_input hk threePanel (groupBox_present hk threePanel) three_trial_member
  have eqb : panel=panelBounds 3 33 := by unfold panel panelBounds; rfl
  have wt (j : ℕ) : (ceiling j).Contains (panelUpper 3 33 j) := by
    by_cases hj : j<headSize
    · have good := I.valid_of_contains (inp.head j hj).2.1
      rw [ceiling,if_pos hj,eqb,panelUpper,inputUpper,if_pos hj,ThreeBox.upperPt,if_pos good]
      exact ⟨le_rfl,le_rfl⟩
    · rw [ceiling,if_neg hj,cap_real _ (le_of_not_gt hj)]
      convert! I.contains_rat 11 (6*((j:ℤ)+1)) (by positivity) using 1 <;> push_cast <;> field_simp <;> ring
  have hs : (sum R fun j =>
      let d := sub y[j]! (moment (atoms row3) (j+1))
      overNat (mul (ceiling j) (mul d d)) (j+1)).Contains (∑ j ∈ Finset.range R,head j) := by
    apply packed_sum; intro j hj
    have d := I.contains_sub (images_contain j hj) (trial_moment row3 (by simp [trials]) (j+1))
    simpa only [head,diff,z,y,trial,Nat.cast_add_one,sq] using
      I.contains_overNat (I.contains_mul (wt j) (I.contains_mul d d)) (Nat.zero_lt_succ j)
  have pr : 0<R := by decide
  have last := images_contain (R-1) (by omega)
  rw [Nat.sub_add_cancel pr] at last
  have vb := I.contains_maxI last (trial_moment row3 (by simp [trials]) (R+1))
  let d := (∑ j ∈ Finset.range R,head j)+(11/(6*(R:ℝ)))*v^2
  have p := I.contains_rat 11 (6*(R:ℤ)) (by positivity)
  refine ⟨d,?_,?_⟩
  · simpa only [ThreeLeft.residual,hs,d,v,y,z,trial,pow_two,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
      I.contains_add hs (I.contains_mul p (I.contains_mul vb vb))
  · have dist := distance_head_tail_scaled z trial 1 R (by decide) pr (panelUpper 3 33)
      (fun j => (panel_upper_positive hk threePanel j).le) (by norm_num : (0:ℝ)<11/6)
      (fun j hj => (cap_real j (by exact (show headSize≤R by decide).trans hj)).le) v (le_max_left ..) (le_max_right ..)
    refine dist.trans_eq ?_
    simp only [pow_one,Nat.cast_one,div_one,d]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; dsimp only [head,diff]; ring
    · field_simp <;> ring

end SPA.ThreeLeft
