module
public import SPAnalysis.OperatorBridge
import all SPAnalysis.OperatorBridge
public import SPAnalysis.CommonInverse
import all SPAnalysis.CommonInverse
public import SPAnalysis.InverseCaps
import all SPAnalysis.InverseCaps
public import SPAnalysis.Global
import all SPAnalysis.Global
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal

namespace SurveyPropagation.Common

private def qCap (k j : ℕ) : ℚ :=
  let e := (121/100:ℚ)*k*(1/2:ℚ)^k
  min ((1/2:ℚ)^(j+2)+e*(1/2-(1/2:ℚ)^(j+2)))
    ((7/4:ℚ)*(((j:ℚ)+1)/((j:ℚ)+2))^(j+1)/((j:ℚ)+2))

private def qCoeff (j : ℕ) : ℚ := 2*(∑ i ∈ Finset.range (j+1), 1/((i:ℚ)+1))/((j:ℚ)+2)
private def qTail (k : ℕ) : ℚ := (11/4:ℚ)*qCap k 64^(k-2)
private def Jbound (k : ℕ) : ℚ := (∑ j ∈ Finset.range 64, qCap k j^(k-1)) + qTail k
private def Bbound (k : ℕ) : ℚ := (∑ j ∈ Finset.range 64, qCoeff j*qCap k j^(k-1)) + qTail k
private def rateCap (k : ℕ) : ℚ := (693148/1000000:ℚ)*k*2^k/2

private theorem cap_real {k : ℕ} {x : Law} (hx : inClass k x) (j : ℕ) :
    moment x (j+2) ≤ (qCap k j:ℝ) := by
  unfold qCap
  push_cast
  apply le_min
  · simpa only [b,epsilon,p] using hx.2.1 (j+2) (by omega)
  · have sharp := sharp_inverse_moment x hx.2.2.1 (j+1) (by omega)
    push_cast at sharp
    have ci := mul_le_mul_of_nonneg_right (show inverseMoment x-1 ≤ 7/4 by linarith only [hx.2.2.2])
      (show 0 ≤ (((j:ℝ)+1)/((j:ℝ)+1+1))^(j+1) by positivity)
    convert sharp.trans (div_le_div_of_nonneg_right ci (by positivity)) using 1 <;> ring

private theorem coeff_cast (j : ℕ) : (qCoeff j : ℝ) = Fourier.logSquareCoeff j := by
  simp [qCoeff,Fourier.logSquareCoeff]

private theorem tail_real {k : ℕ} (hk : 2 < k) {x : Law} (hx : inClass k x) :
    (∑' j, (moment x (j+64+2))^(k-1)) ≤ (qTail k : ℝ) := by
  let u := (qCap k 64 : ℝ)
  have cap : moment x (64+2) ≤ u := cap_real hx 64
  have un := (moment_nonneg _ _).trans cap
  have terms (j : ℕ) : (moment x (j+64+2))^(k-1) ≤ u^(k-2)*moment x j := by
    rw [show k-1=(k-2)+1 by omega,pow_succ]
    have up := (moment_antitone x (by omega : 64+2 ≤ j+64+2)).trans cap
    exact mul_le_mul (pow_le_pow_left₀ (moment_nonneg _ _) up _) (moment_antitone x (by omega))
      (moment_nonneg _ _) (pow_nonneg un _)
  have sm := (warning_tail (k-1) (by omega) x hx.2.2.1).summable
  have sumT := ((summable_nat_add_iff 64).mpr sm).tsum_le_tsum terms ((hasSum_moments x hx.2.2.1).summable.mul_left (u^(k-2)))
  rw [tsum_mul_left,(hasSum_moments x hx.2.2.1).tsum_eq] at sumT
  have c := mul_le_mul_of_nonneg_left hx.2.2.2 (pow_nonneg un (k-2))
  unfold qTail
  push_cast
  exact sumT.trans (c.trans_eq (mul_comm _ _))

private theorem head_and_tail {k : ℕ} (hk : 2 < k) {x : Law} (hx : inClass k x) :
    warningTail k x ≤ (Jbound k:ℝ) ∧
    (∫ u, (logCost u)^2 ∂(productLaw (k-1) (by omega) x : Measure Message)) ≤ (Bbound k:ℝ) := by
  have cap (j : ℕ) := pow_le_pow_left₀ (moment_nonneg x (j+2)) (cap_real hx j) (k-1)
  have st := tail_real hk hx
  have sm := (warning_tail (k-1) (by omega) x hx.2.2.1).summable
  have split := sm.sum_add_tsum_nat_add 64
  have bb := Fourier.logCost_warning_sq_cutoff x hx.2.2.1 (k-1) 64 (by omega)
  unfold Jbound Bbound warningTail
  push_cast
  constructor
  · rw [←split]
    exact add_le_add (Finset.sum_le_sum (fun j _ => cap j)) st
  · apply bb.trans (add_le_add (Finset.sum_le_sum ?_) st)
    intro j _
    rw [coeff_cast]
    exact mul_le_mul_of_nonneg_left (cap j) (by unfold Fourier.logSquareCoeff; positivity)

set_option maxRecDepth 10000 in
/-- Both finite sums are over rationals. The last term covers every
order after 65 using the total inverse moment and the cap at 66. -/
private theorem small_numbers :
    rateCap 5*Jbound 5 ≤ 573/1000 ∧ rateCap 5*Bbound 5 ≤ 281/500 ∧
    rateCap 6*Jbound 6 ≤ 1/4 ∧ rateCap 6*Bbound 6 ≤ 49/200 := by
  decide +kernel

private theorem actual_rate {k : ℕ} (hk : 5 ≤ k) {t : ℝ} (ht : t ∈ domain k) :
    (countRate k t.toNNReal:ℝ) ≤ (rateCap k : ℝ) := by
  have pos := density_pos k (by omega) t ht
  have u := ht.2
  rw [rightDensity,if_neg (by omega)] at u
  have logu : Real.log 2 ≤ 693148/1000000 := by linarith only [Real.log_two_lt_d9]
  have m := mul_le_mul_of_nonneg_left logu (show 0 ≤ (2:ℝ)^k by positivity)
  have v := mul_le_mul_of_nonneg_left (u.trans m) (show 0 ≤ (k:ℝ) by positivity)
  unfold rateCap countRate
  push_cast
  rw [Real.coe_toNNReal _ pos.le]
  linarith only [v]

theorem five_six_field_scales {k : ℕ} (small : k=5 ∨ k=6) {t : ℝ} (ht : t ∈ domain k)
    {x : Law} (hx : inClass k x) :
    let ρ := (countRate k t.toNNReal:ℝ)
    ρ*warningTail k x ≤ (if k=5 then 573/1000 else 1/4) ∧
    ρ*(∫ u, (logCost u)^2 ∂(productLaw (k-1) (by omega) x : Measure Message)) ≤
      (if k=5 then 281/500 else 49/200) := by
  have hk : 5 ≤ k := by omega
  have a := head_and_tail (by omega : 2 < k) hx
  have r := actual_rate hk ht
  have rn := (countRate k t.toNNReal).coe_nonneg.trans r
  have j := mul_le_mul r a.1 (tsum_nonneg (fun n => pow_nonneg (moment_nonneg x (n+2)) (k-1))) rn
  have b := mul_le_mul r a.2 (integral_nonneg (fun p => sq_nonneg (logCost p))) rn
  obtain ⟨j5,b5,j6,b6⟩ := small_numbers
  have cast {u v w : ℚ} (h : u*v ≤ w) : (u:ℝ)*(v:ℝ) ≤ (w:ℝ) := by
    rw [←Rat.cast_mul]; exact Rat.cast_le.mpr h
  rcases small with rfl|rfl
  · simpa only [if_true,Rat.cast_div,Rat.cast_ofNat] using And.intro (j.trans (cast j5)) (b.trans (cast b5))
  · simpa only [if_neg (by decide : ¬(6:ℕ)=5),Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using And.intro (j.trans (cast j6)) (b.trans (cast b6))

end SurveyPropagation.Common

