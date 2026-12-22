module
public import EndpointAudit.RoundedBinomial
import all EndpointAudit.RoundedBinomial
public import SPAnalysis.Intervals
import all SPAnalysis.Intervals
public import SPAnalysis.RecurrenceGrowth
import all SPAnalysis.RecurrenceGrowth
@[expose] public section


noncomputable section
open scoped BigOperators

namespace SurveyPropagation.Fourier

private def raw (p : ℤ × ℤ) : ℂ := ⟨p.1,p.2⟩

private def factor (n j h : ℕ) : ℂ :=
  ((h:ℂ)-node n ((j:ℝ)/16))/(((h:ℝ)+1:ℝ):ℂ)

private theorem floor_error (a d : ℤ) (hd : 0<d) :
    |((a/d:ℤ):ℝ)-(a:ℝ)/d| ≤ 1 := by
  have hi : (a:ℝ) / d < ((a/d:ℤ):ℝ)+1 := by
    apply (div_lt_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).2
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hd
  exact abs_le.mpr ⟨by linarith only [hi],by linarith only [SPA.I.ediv_real_le a d hd]⟩

private theorem one_round (n j h : ℕ) (re im : ℤ) :
    ‖raw (SPA.RoundedBinomial.step n j (h+1) re im) - factor n j h * raw (re,im)‖ ≤ 2 := by
  let f : ℤ := 16*(2*(h:ℤ)-n)
  let d : ℤ := 32*((h:ℤ)+1)
  let b : ℤ := 2*j
  have pos : 0<d := by dsimp [d]; positivity
  have R := floor_error (f*re+b*im) d pos
  have I := floor_error (f*im-b*re) d pos
  have q : SPA.RoundedBinomial.step n j (h+1) re im = ((f*re+b*im)/d,(f*im-b*re)/d) := by
    simp [SPA.RoundedBinomial.step,f,d,b]
  have fv : (factor n j h).re=((h:ℝ)-(n:ℝ)/2)/((h:ℝ)+1) := by
    rw [factor,Complex.div_ofReal_re,Complex.sub_re]; simp [node]
  have fi : (factor n j h).im= -((j:ℝ)/16)/((h:ℝ)+1) := by
    rw [factor,Complex.div_ofReal_im,Complex.sub_im]; simp [node]
  have vr : (factor n j h*raw (re,im)).re=((f*re+b*im:ℤ):ℝ)/d := by
    rw [Complex.mul_re,fv,fi]; simp [raw,f,d,b]; field_simp; ring
  have vi : (factor n j h*raw (re,im)).im=((f*im-b*re:ℤ):ℝ)/d := by
    rw [Complex.mul_im,fv,fi]; simp [raw,f,d,b]; field_simp; ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,vr,vi,q]
  exact (add_le_add R I).trans_eq (by norm_num)

private theorem factor_bound {n j : ℕ} (hn : n≤32) (hj : j≤1024) (h : ℕ) :
    ‖factor n j h‖ ≤ Real.sqrt (1+(66:ℝ)^2/((h:ℝ)+1)^2) := by
  let x : ℝ := (n:ℝ)/2
  let y : ℝ := (j:ℝ)/16
  have x0 : 0≤x := by dsimp [x]; positivity
  have y0 : 0≤y := by dsimp [y]; positivity
  have xu : x≤16 := by dsimp [x]; linarith only [show (n:ℝ)≤32 by exact_mod_cast hn]
  have yu : y≤64 := by dsimp [y]; linarith only [show (j:ℝ)≤1024 by exact_mod_cast hj]
  have sq : ‖(h:ℂ)-node n ((j:ℝ)/16)‖^2=((h:ℝ)-x)^2+y^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp [node,x,y]; ring
  have bound : ((h:ℝ)-x)^2+y^2≤((h:ℝ)+1)^2+66^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) x0,Nat.cast_nonneg (α := ℝ) h,
      pow_le_pow_left₀ x0 xu 2,pow_le_pow_left₀ y0 yu 2]
  rw [factor,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,sq,div_le_iff₀ (by positivity : 0<((h:ℝ)+1)^2)]
  convert bound using 1 <;> field_simp

private def block (n j a m : ℕ) := ∏ i ∈ Finset.range m, factor n j (a+i)

private theorem block_bound {n j : ℕ} (hn : n≤32) (hj : j≤1024) (a m : ℕ) :
    ‖block n j a m‖ ≤ 2^160 := by
  rw [block,norm_prod]
  exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => factor_bound hn hj (a+i))).trans
    (checked_rounding_growth a m).le

def rawValue (n j h : ℕ) := raw (SPA.RoundedBinomial.value n j h)

private theorem raw_tick (n j h : ℕ) :
    ‖rawValue n j (h+1)-factor n j h * rawValue n j h‖ ≤ 2 := by
  simp only [rawValue,SPA.RoundedBinomial.value]
  cases hv : SPA.RoundedBinomial.value n j h with
  | mk re im => exact one_round n j h re im

private theorem accumulated_error {n j : ℕ} (hn : n≤32) (hj : j≤1024) (a m : ℕ) :
    ‖rawValue n j (a+m) - block n j a m * rawValue n j a‖ ≤ m*(2:ℝ)^160*2 := by
  induction m generalizing a with
  | zero => simp [block]
  | succ m ih =>
    have split : block n j a (m+1)=block n j (a+1) m * factor n j a := by
      simp [block,Finset.prod_range_succ',Nat.add_left_comm,Nat.add_comm]
    have H := ih (a+1)
    rw [show a+(m+1)=a+1+m by omega,split]
    have eqn : rawValue n j (a+1+m) - block n j (a+1) m * factor n j a * rawValue n j a =
        (rawValue n j (a+1+m)-block n j (a+1) m*rawValue n j (a+1))+
        block n j (a+1) m*(rawValue n j (a+1)-factor n j a*rawValue n j a) := by ring
    rw [eqn]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Nat.cast_succ]
    have step := mul_le_mul (block_bound hn hj (a+1) m) (raw_tick n j a) (norm_nonneg _) (by positivity)
    linarith only [H,step]

/-- At every node processed by the refined left endpoint, the paired
integer divisions used in PrintedLeft approximate the true complex
Taylor coefficient to within the allowance charged by its verifier. -/
theorem printed_coefficient_error {n j : ℕ} (hn : n≤32) (hj : j≤1024) (h : ℕ) :
    ‖rawValue n j h / (((2:ℝ)^320:ℝ):ℂ) - coefficient (node n ((j:ℝ)/16)) h‖ ≤
      2*h/(2:ℝ)^160 := by
  have bb (m : ℕ) : block n j 0 m=coefficient (node n ((j:ℝ)/16)) m := by
    induction m with
    | zero => simp [block,coefficient]
    | succ m ih =>
      change (∏ i ∈ Finset.range (m+1), factor n j (0+i))=_
      rw [Finset.prod_range_succ,show (∏ i ∈ Finset.range m, factor n j (0+i))=block n j 0 m by rfl,ih,
        Nat.zero_add,coefficient,factor]
      push_cast; ring
  have H := accumulated_error hn hj 0 h
  have initial : rawValue n j 0=(((2:ℝ)^320:ℝ):ℂ) := by
    apply Complex.ext
    · change ((2^320:ℤ):ℝ)=(2:ℝ)^320; push_cast; rfl
    · change ((0:ℤ):ℝ)=0; exact Int.cast_zero
  rw [Nat.zero_add,bb,initial] at H
  have nz : (((2:ℝ)^320:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [div_sub' nz,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity : 0<(2:ℝ)^320)]
  rw [mul_comm (((2:ℝ)^320:ℝ):ℂ)]
  refine H.trans_eq ?_
  rw [show (2:ℝ)^320=((2:ℝ)^160)^2 by rw [←pow_mul]]
  field_simp

end SurveyPropagation.Fourier
