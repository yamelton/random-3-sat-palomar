module
public import SPAnalysis.ResolvedCells
import all SPAnalysis.ResolvedCells
public import SPAnalysis.SmallInvariance
import all SPAnalysis.SmallInvariance
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

private theorem mean_power (x : SurveyPropagation.Law) (h : ℕ) :
    (SurveyPropagation.moment x 1)^h ≤ SurveyPropagation.moment x h := by
  let μ := SurveyPropagation.moment x 1
  let c := (h:ℝ)*μ^(h-1)
  have hi : Integrable (fun r : Message => (r:ℝ)) (x:Measure Message) := by simpa using integrable_monomial x 1
  have li : Integrable (fun r : Message => c*((r:ℝ)-μ)) (x:Measure Message) := (hi.sub (integrable_const μ)).const_mul c
  have cmp := integral_mono ((integrable_const (μ:=(x:Measure Message)) (μ^h)).add li) (integrable_monomial x h)
    (fun r => by
      have p := powerGap_nonneg h r.2.1 (moment_nonneg x 1)
      change μ^h+c*((r:ℝ)-μ)≤(r:ℝ)^h
      change 0≤(r:ℝ)^h-μ^h-c*((r:ℝ)-μ) at p; linarith only [p])
  change (∫ r : Message, μ^h+c*((r:ℝ)-μ) ∂(x:Measure Message))≤SurveyPropagation.moment x h at cmp
  rw [integral_add (integrable_const (μ^h)) li,integral_const_mul,integral_sub hi (integrable_const μ)] at cmp
  simpa [μ,SurveyPropagation.moment] using cmp

/-- Integral-test tail bound, with a telescoping majorant, for the actual
fourth powers of the moments under the common inverse-moment cap. -/
theorem five_tail (x : SurveyPropagation.Law) (hc : Common.inClass 5 x) (H : ℕ) (hp : 0<H) :
    (∑' j, (SurveyPropagation.moment x (j+(H+1)))^4) ≤ (7/8:ℝ)^4/(3*(H:ℝ)^3) := by
  let F := fun j : ℕ => (7/8:ℝ)^4/(3*((j:ℝ)+H)^3)
  have step (j : ℕ) : (SurveyPropagation.moment x (j+(H+1)))^4 ≤ F j-F (j+1) := by
    let u := (j:ℝ)+H
    have up : 0<u := by dsimp [u]; positivity
    have bound := simple_inverse_moment x hc.2.2.1 (j+H) (by omega)
    rw [Nat.cast_add] at bound
    have high : SurveyPropagation.moment x (j+(H+1))≤(7/8)/(u+1) := by
      apply bound.trans
      change (inverseMoment x-1)/(2*(u+1))≤_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hc.2.2.2 (show 0≤u+1 by linarith)]
    apply (pow_le_pow_left₀ (moment_nonneg _ _) high 4).trans
    have e : ((j+1:ℕ):ℝ)+H=u+1 := by simp [u]; ring
    simp only [F,e]
    change ((7/8)/(u+1))^4≤(7/8)^4/(3*u^3)-(7/8)^4/(3*(u+1)^3)
    field_simp
    nlinarith only [up,sq_nonneg u,show 0≤u^3 by positivity]
  have sums (n : ℕ) : (∑ j ∈ Finset.range n,(SurveyPropagation.moment x (j+(H+1)))^4) ≤ F 0-F n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith only [ih,step n]
  apply Real.tsum_le_of_sum_range_le (fun j => pow_nonneg (moment_nonneg _ _) _)
  intro n
  have fn : 0≤F n := by dsimp [F]; positivity
  simpa only [F,Nat.cast_zero,zero_add] using (sums n).trans (sub_le_self (F 0) fn)

private theorem low_mean_box : (lowMean 5).Contains (31/64:ℝ) := by
  have one' : one.Contains 1 := by simpa [one] using I.contains_whole 1
  have p := I.contains_rat 1 32 (by decide)
  convert! I.contains_overNat (I.contains_sub one' p) (by decide : 0<2) using 1 <;> norm_num

private theorem eps_five : (epsilon 5).Contains (Common.epsilon 5) := by
  have h := I.contains_mul (I.contains_rat (121*5) 100 (by decide)) (I.contains_rat 1 (2^5) (by decide))
  convert! h using 1 <;> norm_num [epsilon,prob,Common.epsilon,Common.p]

private theorem cap_box (h : ℕ) (hp : 0<h) :
    (commonCap 5 h).Contains (min (Common.b 5 h) ((7:ℝ)*(h-1:ℕ)^(h-1)/(4*(h:ℝ)^h))) := by
  rw [commonCap,if_neg hp.ne']
  have e := eps_five
  have num := I.contains_sub (show one.Contains 1 by simpa [one] using I.contains_whole 1) e
  have den : 0<2^h := Nat.pow_pos (by decide)
  apply I.contains_minI _ _
  · have h1 := I.contains_add (I.contains_overNat e (by decide : 0<2)) (I.contains_overNat num den)
    convert! h1 using 1
    simp only [Common.b,Nat.cast_ofNat,Nat.cast_pow,one_div,inv_pow]
    ring
  · have h2 := I.contains_rat (7*(h-1:ℕ)^(h-1)) (4*(h:ℤ)^h) (by positivity)
    rw [←show ((h-1:ℕ):ℤ)=(h:ℤ)-1 by omega]
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow] using h2

private theorem cap_real (x : SurveyPropagation.Law) (hx : Common.inClass 5 x) (j : ℕ) :
    SurveyPropagation.moment x (j+1) ≤ min (Common.b 5 (j+1)) ((7:ℝ)*(j:ℝ)^j/(4*(((j+1:ℕ):ℝ)^(j+1)))) := by
  refine le_min (hx.2.1 _ (by omega)) ?_
  cases j with
  | zero =>
    have m := hx.2.1 1 (by decide)
    norm_num [Common.b] at m ⊢; linarith
  | succ j =>
    let n := j+1
    have h := sharp_inverse_moment x hx.2.2.1 n (by omega)
    have a := mul_le_mul_of_nonneg_right (show inverseMoment x-1≤7/4 by linarith only [hx.2.2.2])
      (show 0≤((n:ℝ)/(n+1))^n by positivity)
    apply h.trans ((div_le_div_of_nonneg_right a (by positivity)).trans_eq ?_)
    change 7/4*((n:ℝ)/(n+1))^n/(n+1)=7*(n:ℝ)^n/(4*((n+1:ℕ):ℝ)^(n+1))
    have identity (m : ℕ) : 7/4*((m:ℝ)/(m+1))^m/(m+1)=7*(m:ℝ)^m/(4*((m+1:ℕ):ℝ)^(m+1)) := by
      simp only [Nat.cast_add_one,div_pow,pow_succ ((m:ℝ)+1) m]
      field_simp <;> ring
    exact identity n

private theorem mul_lo {a b : I} (ha : 0≤a.lo) (hb : 0≤b.lo) : 0≤(mul a b).lo := by
  unfold mul; split
  · decide
  · simp only [ha,hb,if_true]
    exact Int.ediv_nonneg (mul_nonneg ha hb) (by decide)

private abbrev PowLoop := MProd ℕ (MProd I I)
private def bitStep (_ : ℕ) (s : PowLoop) : ForInStep PowLoop :=
  if s.1%2=1 then .yield ⟨s.1/2,mul s.2.1 s.2.1,mul s.2.2 s.2.1⟩
  else .yield ⟨s.1/2,mul s.2.1 s.2.1,s.2.2⟩
private def accVal : PowLoop → I | ⟨_,_,a⟩ => a
private theorem pow_lo (n : ℕ) (a : I) (ha : 0≤a.lo) : 0≤(powI a n).lo := by
  have loop (ks : List ℕ) (i : ℕ) (u v : I) (hu : 0≤u.lo) (hv : 0≤v.lo) :
      0≤(accVal (forIn (m:=Id) ks (⟨i,u,v⟩ : PowLoop) bitStep)).lo := by
    induction ks generalizing i u v with
    | nil => exact hv
    | cons j js ih =>
      rw [List.forIn_cons]; by_cases odd : i%2=1
      · simp only [bitStep,odd,if_true]; exact ih _ _ _ (mul_lo hu hu) (mul_lo hv hu)
      · simp only [bitStep,odd,if_false]; exact ih _ _ _ (mul_lo hu hu) hv
  change 0≤(accVal (forIn (m:=Id) [:n.log2+1] (⟨n,a,one⟩ : PowLoop) bitStep)).lo
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ n a one ha (by decide)

theorem five_moment_input (x : SurveyPropagation.Law) (hx : Common.inClass 5 x) :
    Nonempty (MomentInput 5 boundsFive x) := by
  let low := fun i : ℕ => boundsFive.lower[i]!.lower
  let high := fun i : ℕ => boundsFive.upper[i]!.upper
  refine ⟨⟨low,high,hx.2.2.1,?_,?_⟩⟩
  · intro i hi
    have bot := I.contains_powI low_mean_box (i+1)
    have top := cap_box (i+1) (by omega)
    have bl : boundsFive.lower[i]! = lowerPt (powI (lowMean 5) (i+1)) := by
      simp [boundsFive,getElem!_pos,hi]
    have bu : boundsFive.upper[i]! = upperPt (commonCap 5 (i+1)) := by
      simp [boundsFive,getElem!_pos,hi]
    have p := pow_lo (i+1) (lowMean 5) (by decide)
    have m := (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤31/64) (show (31/64:ℝ)≤SurveyPropagation.moment x 1 by
      exact (show (31/64:ℝ)=(1-Common.p 5)/2 by norm_num [Common.p]) ▸ hx.1) (i+1)).trans (mean_power x (i+1))
    change _ ∧ _ ∧ 0≤boundsFive.lower[i]!.lower ∧ boundsFive.lower[i]!.lower≤_ ∧ _≤boundsFive.upper[i]!.upper
    dsimp only [low,high]; rw [bl,bu]
    simp only [lowerPt,upperPt,I.valid_of_contains bot,I.valid_of_contains top,if_true,I.Contains,I.lower,I.upper,le_refl,true_and]
    exact ⟨div_nonneg (by exact_mod_cast p) I.unit_pos.le,bot.1.trans m,(cap_real x hx i).trans (by simpa using! top.2)⟩
  · have b := five_tail x hx headSize (by decide)
    have h := I.contains_rat (7^4) (8^4*3*headSize^3) (by decide)
    exact b.trans (by convert h.2 using 1 <;> norm_num [boundsFive,headSize])

end SPA.Global
