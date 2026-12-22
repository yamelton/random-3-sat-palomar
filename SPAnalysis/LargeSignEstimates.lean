module
public import SPAnalysis.ScoreGain
import all SPAnalysis.ScoreGain
public import SPAnalysis.LargeSlope
import all SPAnalysis.LargeSlope
public import SPAnalysis.Global
import all SPAnalysis.Global
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SurveyPropagation.Common

/-- The supporting tangent at 1/2 controls the downward error in every
moment using the first moment alone. -/
private theorem lower_moment (x : Law) (h : ℕ) :
    (1/2:ℝ)^h + h*(1/2:ℝ)^(h-1)*(moment x 1-1/2) ≤ moment x h := by
  let c := (h:ℝ)*(1/2:ℝ)^(h-1)
  have ix : Integrable (fun r : Message => (r:ℝ)) (x : Measure Message) := by
    simpa using integrable_monomial x 1
  have lin := (integrable_const (μ := (x : Measure Message)) ((1/2:ℝ)^h)).add
    ((ix.sub (integrable_const (1/2:ℝ))).const_mul c)
  have cmp := integral_mono lin (integrable_monomial x h) (fun r => by
    have u := powerGap_nonneg h r.2.1 (by norm_num : (0:ℝ) ≤ 1/2)
    dsimp [powerGap] at u
    dsimp [c]
    linarith only [u])
  change (∫ r : Message, (1/2:ℝ)^h+c*((r:ℝ)-1/2) ∂(x : Measure Message)) ≤ moment x h at cmp
  have li : Integrable (fun r : Message => c*((r:ℝ)-(1/2:ℝ))) (x : Measure Message) :=
    (ix.sub (integrable_const (1/2:ℝ))).const_mul c
  rw [integral_add (integrable_const ((1/2:ℝ)^h)) li,
    integral_const_mul,integral_sub ix (integrable_const (1/2:ℝ))] at cmp
  simpa only [integral_const,measureReal_univ_eq_one,one_smul,c,moment,pow_one] using cmp

private theorem linear_coefficient (h : ℕ) : (h+1:ℕ)*(1/2:ℝ)^h ≤ 1 := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hu : (1/2:ℝ)^h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    push_cast at ih ⊢
    rw [pow_succ]
    linarith only [ih,hu]

theorem point_moment_error {k : ℕ} (hk : 11 ≤ k) {x : Law} (hx : inClass k x)
    (j : ℕ) : |moment x (j+1)-moment initial (j+1)| ≤ (61/100:ℝ)*k*p k := by
  have hp : 0 ≤ p k := by unfold p; positivity
  have kn : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have m := hx.1
  have low := lower_moment x (j+1)
  rw [Nat.add_sub_cancel] at low
  have c0 : 0 ≤ ((j+1:ℕ):ℝ)*(1/2:ℝ)^j := by positivity
  have order := mul_le_mul_of_nonneg_left m c0
  have cm := mul_le_mul_of_nonneg_right (linear_coefficient j) hp
  have km := mul_le_mul_of_nonneg_right kn hp
  rw [initial_moment]
  apply abs_le.mpr
  constructor
  · nlinarith only [low,order,cm,km,hp]
  · have cap := hx.2.1 (j+1) (Nat.succ_pos j)
    have err := mul_nonneg (epsilon_nonneg k) (show 0 ≤ (1/2:ℝ)^(j+1) by positivity)
    dsimp [b,epsilon] at cap err
    nlinarith only [cap,err,mul_nonneg (by exact_mod_cast (Nat.zero_le k) : (0:ℝ) ≤ k) hp]

private theorem cap_for {k : ℕ} (hk : 11 ≤ k) (h : ℕ) (hh : 1 ≤ h) : b k h ≤ b 11 h := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (cap_step (by omega) hh).trans ih

private theorem tail_scale {k : ℕ} (hk : 11 ≤ k) :
    (k:ℝ)^2*((13/50:ℝ)^(k-2)/2+5*(13/100:ℝ)^(k-3)) ≤ p k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [p]
  | succ k hk ih =>
    have h : (11:ℝ) ≤ k := by exact_mod_cast hk
    have inc : ((k:ℝ)+1)^2*(13/50) ≤ (k:ℝ)^2/2 := by
      nlinarith only [sq_nonneg ((k:ℝ)-11),h]
    have aa := mul_le_mul_of_nonneg_right inc (show 0 ≤ (13/50:ℝ)^(k-2)/2 by positivity)
    have bb := mul_le_mul_of_nonneg_right inc (show 0 ≤ 5*(13/100:ℝ)^(k-3) by positivity)
    have pos := mul_nonneg (sq_nonneg ((k:ℝ)+1)) (show 0 ≤ (13/100:ℝ)^(k-3) by positivity)
    rw [Nat.cast_add_one,show k+1-2=(k-2)+1 by omega,show k+1-3=(k-3)+1 by omega,
      pow_succ (13/50:ℝ),pow_succ (13/100:ℝ),show p (k+1)=p k/2 by unfold p; rw [pow_succ]; ring]
    linarith only [aa,bb,ih,pos]

/-- A bound on the entire Taylor error series when the trial is the
ordinary initial law. Orders one and two are retained individually. -/
theorem point_gap_series {k : ℕ} (hk : 11 ≤ k) {x : Law} (hx : inClass k x) :
    (∑' j, momentGap k x initial j) ≤ (k:ℝ)^2/2*(1+(61/100:ℝ)^2)*(p k)^3 := by
  let C := (k:ℝ)^2/2
  let A := (61/100:ℝ)*k*p k
  let F (j : ℕ) := moment x j + moment initial j
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : 0 ≤ p k := by unfold p; positivity
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have da (j : ℕ) : (moment x (j+1)-moment initial (j+1))^2 ≤ A^2 :=
    (sq_le_sq).mpr ((point_moment_error hk hx j).trans_eq (abs_of_nonneg ha).symm)
  have cmp (j : ℕ) {u : ℝ} (xu : moment x (j+1) ≤ u) (iu : moment initial (j+1) ≤ u) :
      momentGap k x initial j ≤ C*u^(k-2)*(moment x (j+1)-moment initial (j+1))^2/(j+1:ℕ) := by
    have tay := powerGap_le_quadratic (k-2) (moment_nonneg x (j+1)) (moment_nonneg initial (j+1)) xu iu
    rw [show k-2+2=k by omega,show k-2+1=k-1 by omega,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at tay
    have uu := (moment_nonneg _ _).trans xu
    have cc : (k:ℝ)*((k:ℝ)-1)/2 ≤ C := by dsimp [C]; nlinarith only [Nat.cast_nonneg (α := ℝ) k]
    exact div_le_div_of_nonneg_right ((tay.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cc (pow_nonneg uu _)) (sq_nonneg _)))) (by positivity)
  have m1 : moment x 1 ≤ 1/2 := by simpa [b] using hx.2.1 1 (by decide)
  have er1 : |moment x 1-moment initial 1| ≤ p k / 2 := by
    rw [initial_moment,pow_one,abs_le]; constructor <;> linarith only [hx.1,m1,hp]
  have sq1 := (sq_le_sq).mpr (er1.trans_eq (abs_of_nonneg (by positivity : 0 ≤ p k/2)).symm)
  have hp4 : (1/2:ℝ)^(k-2)=4*p k := by
    unfold p
    conv_rhs => rw [← show k-2+2=k by omega, pow_add]
    ring
  have head : momentGap k x initial 0 ≤ C*(p k)^3 := by
    have e := cmp 0 m1 (show moment initial 1 ≤ 1/2 by simp)
    simp only [zero_add,Nat.cast_one,div_one,hp4] at e
    exact e.trans ((mul_le_mul_of_nonneg_left sq1 (mul_nonneg hC (by positivity))).trans_eq (by ring))
  have caps (h : ℕ) (hh : 1 ≤ h) : moment x h ≤ b 11 h :=
    (hx.2.1 h hh).trans (cap_for hk h hh)
  have mid : momentGap k x initial 1 ≤ C*A^2*((13/50:ℝ)^(k-2)/2) := by
    have u : moment x 2 ≤ 13/50 := (caps 2 (by decide)).trans (by norm_num [b,epsilon,p])
    have e := cmp 1 u (show moment initial 2 ≤ 13/50 by norm_num)
    have z := mul_le_mul_of_nonneg_left (da 1) (mul_nonneg hC (pow_nonneg (by norm_num : (0:ℝ) ≤ 13/50) (k-2)))
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at e z
    exact e.trans ((div_le_div_of_nonneg_right z (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  have tail (j : ℕ) : momentGap k x initial (j+2) ≤ C*A^2*(13/100:ℝ)^(k-3)*F j := by
    let u := max (moment x (j+3)) (moment initial (j+3))
    have xu : moment x (j+3) ≤ u := le_max_left _ _
    have iu : moment initial (j+3) ≤ u := le_max_right _ _
    have u0 := (moment_nonneg _ _).trans xu
    have up : u ≤ 13/100 := max_le
      ((moment_antitone x (by omega : 3 ≤ j+3)).trans ((caps 3 (by decide)).trans (by norm_num [b,epsilon,p])))
      ((moment_antitone initial (by omega : 3 ≤ j+3)).trans (by norm_num))
    have massu : u ≤ F j := max_le
      ((moment_antitone x (by omega : j ≤ j+3)).trans (le_add_of_nonneg_right (moment_nonneg initial j)))
      ((moment_antitone initial (by omega : j ≤ j+3)).trans (le_add_of_nonneg_left (moment_nonneg x j)))
    have pw : u^(k-2) ≤ (13/100:ℝ)^(k-3)*F j := by
      rw [show k-2=(k-3)+1 by omega,pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ u0 up _) massu u0 (by positivity)
    have e := cmp (j+2) xu iu
    have f := div_le_self (mul_nonneg (mul_nonneg hC (pow_nonneg u0 (k-2))) (sq_nonneg (moment x (j+3)-moment initial (j+3))))
      (by exact_mod_cast (show 1 ≤ (j+2)+1 by omega) : (1:ℝ) ≤ ((j+2+1:ℕ):ℝ))
    exact (e.trans f).trans ((mul_le_mul (mul_le_mul_of_nonneg_left pw hC) (da (j+2))
      (sq_nonneg _) (mul_nonneg hC ((pow_nonneg u0 _).trans pw))).trans_eq (by ring))
  have massx := hasSum_moments x hx.2.2.1
  have massi := hasSum_moments initial (initial_mem k).2.2.1
  have mass2 : inverseMoment initial = 2 := by
    change (∫ r : Message, (1-(r:ℝ))⁻¹ ∂Measure.dirac half) = 2
    norm_num [half]
  have sumF : HasSum F (inverseMoment x+inverseMoment initial) := massx.add massi
  have inv : inverseMoment x+inverseMoment initial ≤ 5 := by linarith only [hx.2.2.2,mass2]
  have sm := momentGap_summable k (by omega) x initial hx.2.2.1 (initial_mem k).2.2.1
  have sumT := ((summable_nat_add_iff 2).mpr sm).tsum_le_tsum tail
    (sumF.summable.mul_left (C*A^2*(13/100:ℝ)^(k-3)))
  rw [tsum_mul_left,sumF.tsum_eq] at sumT
  have mult := mul_le_mul_of_nonneg_left inv (show 0 ≤ C*A^2*(13/100:ℝ)^(k-3) by positivity)
  have split := sm.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at split
  have scales := mul_le_mul_of_nonneg_left (tail_scale hk) (show 0 ≤ (61/100:ℝ)^2*(p k)^2 by positivity)
  have scales' : A^2*((13/50:ℝ)^(k-2)/2 + 5*(13/100:ℝ)^(k-3)) ≤ (61/100:ℝ)^2*(p k)^3 := by
    dsimp [A]; linarith only [scales]
  have endBound := mul_le_mul_of_nonneg_left scales' hC
  change _ ≤ C*(1+(61/100:ℝ)^2)*(p k)^3
  linarith only [head,mid,sumT,mult,split,endBound]

theorem fixed_point_score_gap {k : ℕ} (hk : 11 ≤ k) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) (fixed : update k (by omega) t.toNNReal x = x) :
    score k (by omega) t.toNNReal x - score k (by omega) t.toNNReal initial ≤
    (49/100:ℝ)*(k:ℝ)^2*(p k)^2 := by
  have pos := density_pos k (by omega) t ht
  have gain := fixed_trial_score_gap k (by omega) t.toNNReal x initial hx.2.2.1 (initial_mem k).2.2.1 fixed
  rw [Real.coe_toNNReal _ pos.le] at gain
  have hp : 0 ≤ p k := by unfold p; positivity
  have te := ht.2
  rw [rightDensity,if_neg (show k ≠ 3 by omega)] at te
  have tw : (2:ℝ)^k*p k = 1 := by unfold p; rw [←mul_pow]; norm_num
  have cap : t*p k ≤ 694/1000 := by
    have h := mul_le_mul_of_nonneg_right te hp
    rw [mul_right_comm,tw,one_mul] at h
    linarith only [h,Real.log_two_lt_d9]
  have h := mul_le_mul_of_nonneg_left (point_gap_series hk hx) pos.le
  have f := mul_le_mul_of_nonneg_right cap (show 0 ≤ (k:ℝ)^2/2*(1+(61/100:ℝ)^2)*(p k)^2 by positivity)
  have nn := mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg (p k))
  linarith only [gain,h,f,nn]

end SurveyPropagation.Common

