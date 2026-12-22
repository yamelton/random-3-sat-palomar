module
public import Unified.SpectralInsert
import all Unified.SpectralInsert
@[expose] public section


/-! Fair signs at a finite total count. -/
open Set MeasureTheory Filter
noncomputable section
namespace Stationarity.PoissonMix
open Signs AddClause

theorem fair_sign {g : Table} (hs : ∀ i j, g i j = g j i) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal (n+1), (Nat.choose (n+1) p.1 : ℝ) / 2^(n+1) * g p.1 p.2)
     = ∑ p ∈ Finset.antidiagonal n, (Nat.choose n p.1 : ℝ) / 2^n * g (p.1+1) p.2 := by
  let f (p : ℕ × ℕ) := (Nat.choose (n+1) p.1 : ℝ) / 2^(n+1) * g p.1 p.2
  let h (p : ℕ × ℕ) := (p.1:ℝ) * f p
  have E : (n+1:ℝ) * (∑ p ∈ Finset.antidiagonal (n+1), f p) =
      2 * ∑ p ∈ Finset.antidiagonal (n+1), h p := by
    rw [two_mul, ← Finset.Nat.sum_antidiagonal_swap (f := h) (n := n+1)]
    conv_rhs => rhs; rw [Finset.Nat.sum_antidiagonal_swap]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have e := Finset.mem_antidiagonal.mp hp
    have e' : (p.1:ℝ)+p.2 = n+1 := by exact_mod_cast e
    have k : Nat.choose (n+1) p.2 = Nat.choose (n+1) p.1 := by
      rw [← e]; exact Nat.choose_symm_add.symm
    simp only [h,f,Prod.fst_swap,Prod.snd_swap,k,hs p.2 p.1]
    rw [← add_mul, add_comm (p.2:ℝ),e']
  apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
  rw [E,Finset.Nat.sum_antidiagonal_succ]
  have z : h (0,n+1) = 0 := by simp [h]
  rw [z,zero_add,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : (n+1:ℝ) * (Nat.choose n p.1 : ℝ) =
      (Nat.choose (n+1) (p.1+1) : ℝ) * (p.1+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n p.1
  simp only [h,f,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  linarith only [congrArg (fun x => x * g (p.1+1) p.2) e]

theorem site_swap (A B : Law) :
    (∫ z, site z ∂(A : Measure Square).prod (B : Measure Square)) =
    ∫ z, site z ∂(B : Measure Square).prod (A : Measure Square) := by
  rw [← integral_prod_swap site]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  unfold site Z pri post
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm (x.2.1:ℝ), mul_comm (x.2.2:ℝ)]

variable {Q R : Law} {d : ℕ}

theorem cond_succ (hq : PriorSurvival Q) (cq : Calibrated (Q : Measure Square)) (d n : ℕ) :
    conditioned d Q site (n+1) = conditioned d Q (raw d Q) n := by
  unfold conditioned
  rw [fair_sign (g := fun i j => ∫ z, site z ∂pairLaw d Q i j)
    (fun i j => site_swap _ _) n]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb : PriorSurvival (fixedRow d Q p.2) :=
    ⟨fixed_safe hq d _, (inverse_row hq d _).1⟩
  have e := (raw_integral (d := d) (fixedRow_calibrated cq d p.1)
    (fixedRow_calibrated cq d p.2) cq hb).2
  rw [joined_row] at e
  exact congrArg (_ * ·) e.symm

theorem cond_added (hq : PriorSurvival Q) (cq : Calibrated (Q : Measure Square))
    {A B : Law} (ca : Calibrated (A : Measure Square)) (cb : Calibrated (B : Measure Square))
    (d n : ℕ) :
    conditioned d Q (added d A B) n =
      conditioned d Q (raw d B) n - conditioned d Q (raw d A) n := by
  unfold conditioned
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb : PriorSurvival (fixedRow d Q p.2) :=
    ⟨fixed_safe hq d _, (inverse_row hq d _).1⟩
  have hi {W : Law} (cw : Calibrated (W : Measure Square)) :
      Integrable (raw d W) (pairLaw d Q p.1 p.2) :=
    (raw_integral (fixedRow_calibrated cq d p.1) (fixedRow_calibrated cq d p.2) cw hb).1
  rw [← mul_sub, ← integral_sub (hi cb) (hi ca)]
  rfl

theorem cond_zero (Q R : Law) (d : ℕ) : conditioned d Q (raw d R) 0 = 0 := by
  have e : raw d R ((0,0),(0,0)) = 0 := by
    unfold raw
    simp_rw [← insert_site]
    simp [site,Z,pri,post,insert,bracket]
  simp [conditioned,pairLaw,fixedRow,Measure.dirac_prod,Measure.map_dirac,e]
  rw [Measure.map_dirac (show Measurable (Prod.mk ((0,0):Square) : Square → Pair) by fun_prop),integral_dirac]
  exact e

theorem cond_one (hq : PriorSurvival Q) (cq : Calibrated (Q : Measure Square))
    (cr : Calibrated (R : Measure Square)) (d : ℕ) :
    conditioned d Q (raw d R) 1 =
      (1/2:ℝ) * ∫ z, site z ∂(warning d R : Measure Square).prod (warning d Q : Measure Square) := by
  have e (i j : ℕ) : (∫ z, raw d R z ∂pairLaw d Q i j) =
      ∫ z, site z ∂(joined (fixedRow d Q i) (warning d R) : Measure Square).prod
        (fixedRow d Q j : Measure Square) :=
    (raw_integral (fixedRow_calibrated cq d i) (fixedRow_calibrated cq d j) cr
      ⟨fixed_safe hq d _, (inverse_row hq d _).1⟩).2
  have e₀ : (∫ z, raw d R z ∂pairLaw d Q 0 1) =
      ∫ z, site z ∂(warning d R : Measure Square).prod (warning d Q : Measure Square) := by
    rw [e, show joined (fixedRow d Q 0) (warning d R) = warning d R by
      exact joined_zero (warning d R),
      show fixedRow d Q 1 = warning d Q by exact flip_invol (warning d Q)]
  have e₁ : (∫ z, raw d R z ∂pairLaw d Q 1 0) = 0 := by
    rw [e]
    let J := joined (fixedRow d Q 1) (warning d R)
    change (∫ z, site z ∂(J : Measure Square).prod (Measure.dirac ((0,0):Square))) = 0
    have hg : Measurable site := by unfold site bracket; fun_prop
    rw [Measure.prod_dirac,integral_map
      (show Measurable (fun x : Square => (x, ((0,0) : Square))) by fun_prop).aemeasurable
      hg.aestronglyMeasurable]
    simp [site,Z,pri,post,bracket]
  rw [conditioned,Finset.Nat.sum_antidiagonal_succ]
  simp [e₀,e₁]

end Stationarity.PoissonMix
