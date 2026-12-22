module
public import SPAnalysis.ThreeLeftData
import all SPAnalysis.ThreeLeftData
public import SPAnalysis.RoundedCoefficients
import all SPAnalysis.RoundedCoefficients
public import SPAnalysis.FrequencyGrowth
import all SPAnalysis.FrequencyGrowth
@[expose] public section


noncomputable section
open SurveyPropagation.Fourier
namespace SPA.ThreeLeft
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000

private theorem cauchyBound (n j h : ℕ) :
    ‖coefficient (node n ((j:ℝ)/16)) h‖≤(bound n j:ℝ) := by
  have p := coefficient_frequency_bound n h (show 0≤(j:ℝ)/16 by positivity)
  let a := (n+1)/2
  let b := (23*j+159)/160
  have ea : n≤2*a := by dsimp [a]; omega
  have eb : 23*j≤160*b := by dsimp [b]; omega
  have ra : (n:ℝ)≤2*a := by exact_mod_cast ea
  have rb : 23*(j:ℝ)≤160*b := by exact_mod_cast eb
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have pi : Real.pi/32≤(23/160)*Real.log 2 := by linarith only [Real.pi_lt_d6,Real.log_two_gt_d9]
  have e : Real.pi*((j:ℝ)/16)/2≤(b:ℝ)*Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_right pi (Nat.cast_nonneg (α:=ℝ) j),
      mul_le_mul_of_nonneg_right rb log2.le]
  have he := Real.exp_le_exp.mpr e
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  have le : (2:ℝ)^((n:ℝ)/2)≤(2:ℝ)^a := by
    rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ra])
  have num := mul_le_mul le he (Real.exp_pos _).le (by positivity)
  apply p.trans (num.trans_eq _)
  simp [bound,a,b,pow_add]

def approximateReal (n j h : ℕ) : ℝ := ((RoundedBinomial.value n j h).1:ℝ)/(G:ℝ)
def actualReal (n j h : ℕ) : ℝ := (coefficient (node n ((j:ℝ)/16)) h).re

private theorem raw_re (n j h : ℕ) :
    ((rawValue n j h)/(((2:ℝ)^320:ℝ):ℂ)).re=approximateReal n j h := by
  rw [Complex.div_ofReal_re]
  change ((RoundedBinomial.value n j h).1:ℝ)/(2:ℝ)^320=_ 
  simp only [approximateReal,G,Int.cast_pow,Int.cast_ofNat]

private theorem raw_norm (n j h : ℕ) :
    ‖rawValue n j h / (((2:ℝ)^320:ℝ):ℂ)‖ ≤
      (((RoundedBinomial.value n j h).1.natAbs:ℝ)+(RoundedBinomial.value n j h).2.natAbs)/(2:ℝ)^320 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_eq
  change |((RoundedBinomial.value n j h).1:ℝ)|+|((RoundedBinomial.value n j h).2:ℝ)|=_
  simp only [Int.cast_natAbs,Int.cast_abs]

private theorem shortened {n j L h : ℕ} (hn : n≤32) (hj : j≤1024) (lh : L≤h) (hr : h≤R)
    {w : I} (cut : shortTail n j L w=true) {v : ℝ} (wt : w.Contains v) (v0 : 0≤v) :
    |v*(h:ℝ)*actualReal n j h|≤1/(tolerance:ℝ) := by
  unfold shortTail at cut
  split at cut
  · contradiction
  · rename_i no
    have cs : 64*n*n+j*j≤256*(n+2)*L := by omega
    have cast : 64*(n:ℝ)*n+(j:ℝ)*j≤256*(n+2)*(L:ℝ) := by exact_mod_cast cs
    have fc := coefficient_tail (n:=n) (t:=(j:ℝ)/16) lh (by nlinarith only [cast,Nat.cast_nonneg (α:=ℝ) L])
    have approx := printed_coefficient_error hn hj L
    have norm := (norm_le_insert' (coefficient (node n ((j:ℝ)/16)) L)
      (rawValue n j L/(((2:ℝ)^320:ℝ):ℂ)))
    rw [norm_sub_rev] at approx
    have cn : ‖coefficient (node n ((j:ℝ)/16)) L‖ ≤
        (((RoundedBinomial.value n j L).1.natAbs:ℝ)+(RoundedBinomial.value n j L).2.natAbs)/(2:ℝ)^320+2*(R:ℝ)/2^160 := by
      have hl : (L:ℝ)≤R := by exact_mod_cast lh.trans hr
      linarith only [approx,raw_norm n j L,norm,hl]
    have bi := of_decide_eq_true cut
    have exactBound : (w.hi:ℝ)*R*((((RoundedBinomial.value n j L).1.natAbs:ℝ)+(RoundedBinomial.value n j L).2.natAbs)+
        (2*(R:ℝ))*2^160)*(tolerance:ℝ)≤(unit:ℝ)*(2:ℝ)^320 := by
      have z := (Int.cast_le (R:=ℝ)).mpr bi
      simpa only [G,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] using z
    rw [abs_mul,abs_of_nonneg (mul_nonneg v0 (Nat.cast_nonneg _))]
    have hh : (h:ℝ)≤R := by exact_mod_cast hr
    have vh := mul_le_mul wt.2 hh (Nat.cast_nonneg _) (v0.trans wt.2)
    have c := (Complex.abs_re_le_norm _).trans (fc.trans cn)
    apply (mul_le_mul vh c (abs_nonneg _) (mul_nonneg (v0.trans wt.2) (Nat.cast_nonneg _))).trans
    change (w.hi:ℝ)/unit*(R:ℝ)*_≤_
    norm_num [R,tolerance,unit,bits] at exactBound ⊢
    linarith only [exactBound]

private theorem entire_column {n j h : ℕ} (hr : h≤R) {w : I} {v : ℝ} (wt : w.Contains v) (v0 : 0≤v)
    (cut : w.hi*R*bound n j*tolerance≤unit) : |v*(h:ℝ)*actualReal n j h|≤1/(tolerance:ℝ) := by
  have b := (Complex.abs_re_le_norm _).trans (cauchyBound n j h)
  have hh : (h:ℝ)≤R := by exact_mod_cast hr
  have val := mul_le_mul (mul_le_mul wt.2 hh (Nat.cast_nonneg _) (v0.trans wt.2)) b (abs_nonneg _)
    (mul_nonneg (v0.trans wt.2) (Nat.cast_nonneg _))
  have cut' : (w.hi:ℝ)*R*(bound n j:ℝ)*(tolerance:ℝ)≤(unit:ℝ) := by exact_mod_cast cut
  rw [abs_mul,abs_of_nonneg (mul_nonneg v0 (Nat.cast_nonneg _))]
  apply val.trans
  change (w.hi:ℝ)/unit*R*(bound n j:ℝ)≤_
  rw [le_div_iff₀ (by norm_num [tolerance] : 0<(tolerance:ℝ))]
  calc _ = ((w.hi:ℝ)*R*(bound n j:ℝ)*tolerance)/(unit:ℝ) := by ring
       _ ≤ 1 := (div_le_one I.unit_pos).mpr cut'

theorem horizon_le (n j : ℕ) (w : I) : horizon n j w≤R := by
  unfold horizon; split_ifs <;> decide

def surrogate (n j h : ℕ) (w : I) (v : ℝ) := if h≤horizon n j w then
  v*(h:ℝ)*approximateReal n j h else 0

theorem surrogate_error {n j h : ℕ} (hn : n≤32) (hj : j≤1024) (hp : 0<h) (hr : h≤R)
    {w : I} {v : ℝ} (wt : w.Contains v) (v0 : 0≤v) (six : w.hi≤6*unit) :
    |surrogate n j h w v-v*(h:ℝ)*actualReal n j h|≤1/(tolerance:ℝ) := by
  unfold surrogate
  split
  · rw [←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg v0 (Nat.cast_nonneg _))]
    have rr := (Complex.abs_re_le_norm _).trans (printed_coefficient_error hn hj h)
    rw [Complex.sub_re,raw_re] at rr
    have vmax : (v:ℝ)≤6 := wt.2.trans ((div_le_iff₀ I.unit_pos).mpr (by exact_mod_cast six))
    have hh : (h:ℝ)≤R := by exact_mod_cast hr
    have hi := mul_le_mul (mul_le_mul vmax hh (Nat.cast_nonneg _) (by norm_num)) rr (abs_nonneg _)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg (α:=ℝ) R))
    apply hi.trans
    have hh' : (h:ℝ)≤8192 := hh
    norm_num [R,tolerance]; linarith only [hh']
  · rename_i short
    rw [zero_sub,abs_neg]
    unfold horizon at short
    split at short
    · exact entire_column hr wt v0 (by assumption)
    · split at short
      · exact shortened hn hj (by omega) hr (by assumption : shortTail n j 128 w=true) wt v0
      · split at short
        · exact shortened hn hj (by omega) hr (by assumption : shortTail n j 512 w=true) wt v0
        · split at short
          · exact shortened hn hj (by omega) hr (by assumption : shortTail n j 2048 w=true) wt v0
          · contradiction

end SPA.ThreeLeft
