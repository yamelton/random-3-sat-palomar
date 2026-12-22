module
public import SPAnalysis.CommonResidual
import all SPAnalysis.CommonResidual
@[expose] public section


noncomputable section
open SurveyPropagation
namespace SurveyPropagation

private theorem tail_step (m : ℕ) {a : ℝ} (ha : 0<a) :
    (m:ℝ)*(1/(a+1))^m/(a+1) ≤ (1/a)^m-(1/(a+1))^m := by
  let p := (1/(a+1))^m
  have p0 : 0≤p := by dsimp [p]; positivity
  have b := one_add_mul_le_pow (a:=1/a) (by linarith only [one_div_pos.mpr ha]) m
  have step := mul_le_mul_of_nonneg_right b p0
  have id : (1+1/a)^m*p=(1/a)^m := by
    unfold p; rw [←mul_pow]; congr 1; field_simp
  rw [id] at step
  have inv : 1/(a+1) ≤ 1/a := one_div_le_one_div_of_le ha (by linarith)
  have comp := mul_le_mul_of_nonneg_left inv (mul_nonneg (Nat.cast_nonneg m) p0)
  change (m:ℝ)*p/(a+1)≤(1/a)^m-p
  calc
    _ = (m:ℝ)*p*(1/(a+1)) := by ring
    _ ≤ (m:ℝ)*p*(1/a) := comp
    _ = (1+(m:ℝ)*(1/a))*p-p := by ring
    _ ≤ _ := sub_le_sub_right step p

/-- Bound the entire squared distance by finitely many weighted
differences and a telescoping tail starting just after moment R. -/
theorem distance_head_tail (x y : Law) (m R : ℕ) (mp : 0< m) (rp : 0<R) (u : ℕ → ℝ)
    (u0 : ∀ j,0≤u j) (ceiling : ∀ j, R≤j → u j≤1/((j:ℝ)+1))
    (v : ℝ) (vx : moment x R≤v) (vy : moment y (R+1)≤v) :
    let w := fun j : ℕ => (u j)^m/((j:ℝ)+1)
    squaredDistance w x y ≤
      (∑ j ∈ Finset.range R, w j*(moment x (j+1)-moment y (j+1))^2) +
      v^2*(1/(R:ℝ))^m/(m:ℝ) := by
  let f (j : ℕ) := (u j)^m/((j:ℝ)+1)*(moment x (j+1)-moment y (j+1))^2
  let A := v^2/(m:ℝ)
  have mp' : 0<(m:ℝ) := by exact_mod_cast mp
  have rp' : 0<(R:ℝ) := by exact_mod_cast rp
  have f0 (j : ℕ) : 0≤f j := mul_nonneg (div_nonneg (pow_nonneg (u0 j) _) (by positivity)) (sq_nonneg _)
  have vp : 0≤v := (moment_nonneg _ _).trans vx
  have single (j : ℕ) (hj : R≤j) : f j ≤ A*((1/(j:ℝ))^m-(1/((j:ℝ)+1))^m) := by
    have jp : 0<(j:ℝ) := by exact_mod_cast rp.trans_le hj
    have xb := (moment_antitone x (by omega : R≤j+1)).trans vx
    have yb := (moment_antitone y (by omega : R+1≤j+1)).trans vy
    have diff : |moment x (j+1)-moment y (j+1)|≤v :=
      abs_le.mpr ⟨by linarith only [yb,moment_nonneg x (j+1)],by linarith only [xb,moment_nonneg y (j+1)]⟩
    have sq := sq_le_sq' (abs_le.mp diff).1 (abs_le.mp diff).2
    have c := div_le_div_of_nonneg_right (pow_le_pow_left₀ (u0 j) (ceiling j hj) m) (by positivity : 0≤(j:ℝ)+1)
    have h := mul_le_mul c sq (sq_nonneg _) (by positivity)
    have tr := mul_le_mul_of_nonneg_left (tail_step m jp) (by dsimp only [A]; positivity : 0≤A)
    apply h.trans
    convert tr using 1; dsimp [A]; field_simp
  have partial_bound (s : ℕ) : (∑ i ∈ Finset.range s,f (R+i)) ≤ A*((1/(R:ℝ))^m-(1/((R+s:ℕ):ℝ))^m) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ]
      have a := add_le_add ih (single (R+s) (by omega))
      convert a using 1; push_cast; ring
  apply Real.tsum_le_of_sum_range_le f0
  intro N
  have sub : Finset.range N ⊆ Finset.range (R+N) := Finset.range_mono (by omega)
  have up := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => f0 i)
  have rest := partial_bound N
  rw [Finset.sum_range_add] at up
  change (∑ j ∈ Finset.range N, f j)≤(∑ j ∈ Finset.range R, f j)+_
  have t0 : 0≤A*(1/((R+N:ℕ):ℝ))^m := by dsimp [A]; positivity
  apply up.trans
  apply add_le_add_right
  apply rest.trans
  rw [mul_sub]
  calc
    _ ≤ A*(1/(R:ℝ))^m := sub_le_self _ t0
    _ = _ := by dsimp [A]; ring

/-- The tail estimate for the cap C/h, by rescaling the moment weights. -/
theorem distance_head_tail_scaled (x y : Law) (m R : ℕ) (mp : 0< m) (rp : 0<R)
    (u : ℕ → ℝ) (u0 : ∀ j,0≤u j) {C : ℝ} (cp : 0<C)
    (ceiling : ∀ j, R≤j → u j≤C/((j:ℝ)+1)) (v : ℝ) (vx : moment x R≤v) (vy : moment y (R+1)≤v) :
    let w := fun j : ℕ => (u j)^m/((j:ℝ)+1)
    squaredDistance w x y ≤ (∑ j ∈ Finset.range R,w j*(moment x (j+1)-moment y (j+1))^2)
      + v^2*(C/(R:ℝ))^m/(m:ℝ) := by
  let U (j : ℕ) := u j/C
  have cap (j : ℕ) (rj : R≤j) : U j≤1/((j:ℝ)+1) := by
    apply (div_le_iff₀ cp).mpr
    exact (ceiling j rj).trans_eq (by ring)
  have h := distance_head_tail x y m R mp rp U (fun j => div_nonneg (u0 j) cp.le) cap v vx vy
  dsimp only at h ⊢
  have term (j : ℕ) :
      (U j)^m/((j:ℝ)+1)*(moment x (j+1)-moment y (j+1))^2=
        (1/C^m)*((u j)^m/((j:ℝ)+1)*(moment x (j+1)-moment y (j+1))^2) := by
    dsimp only [U]; rw [div_pow]; ring
  unfold squaredDistance at h ⊢
  simp_rw [term] at h
  rw [tsum_mul_left,←Finset.mul_sum] at h
  have cc : 0<C^m := pow_pos cp m
  have up := mul_le_mul_of_nonneg_left h cc.le
  rw [←mul_assoc,mul_one_div_cancel cc.ne',one_mul,mul_add,←mul_assoc,mul_one_div_cancel cc.ne',one_mul] at up
  apply up.trans_eq
  rw [div_pow]; ring

end SurveyPropagation
