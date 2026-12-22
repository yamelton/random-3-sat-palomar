module
public import SPAnalysis.CheckedOddSeries
import all SPAnalysis.CheckedOddSeries
@[expose] public section


noncomputable section
open scoped BigOperators
namespace SPA.I
set_option maxRecDepth 8000

def expSeriesTerm (x : ℝ) (j : ℕ) := x^j/(j.factorial:ℝ)
abbrev ExpSeriesState := MProd I I
def expSeriesNext (v : I) (j : ℕ) (s : ExpSeriesState) : ExpSeriesState :=
  let p := overNat (mul s.2 v) j
  ⟨add s.1 p,p⟩
def expSumBox (v : I) : I :=
  (forIn (m:=Id) [1:57] (⟨one,one⟩ : ExpSeriesState) (fun j s => .yield (expSeriesNext v j s))).1

private theorem term_succ (x : ℝ) (n : ℕ) : expSeriesTerm x (n+1)=expSeriesTerm x n*x/(n+1:ℕ) := by
  rw [expSeriesTerm,expSeriesTerm,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

private theorem mul_lo_nonneg {b c : I} {x y : ℝ} (hb : b.Contains x) (hc : c.Contains y)
    (bp : 0≤b.lo) (cp : 0≤c.lo) : 0≤(mul b c).lo := by
  simp only [mul,valid_of_contains hb,valid_of_contains hc,Bool.and_self,Bool.not_true,if_false,
    bp,cp,if_true]
  exact Int.ediv_nonneg (mul_nonneg bp cp) int_unit_pos.le

private theorem over_lo_nonneg {b : I} {x : ℝ} (hb : b.Contains x) (bp : 0≤b.lo) {j : ℕ} (pj : 0<j) :
    0≤(overNat b j).lo := by
  simp only [overNat,valid_of_contains hb,decide_eq_true pj,Bool.and_self,if_true]
  exact Int.ediv_nonneg bp (Int.ofNat_zero_le _)

theorem exp_sum_contains {v : I} {x : ℝ} (hv : v.Contains x) (low : 0≤v.lo) :
    (expSumBox v).Contains (∑ j ∈ Finset.range 57,expSeriesTerm x j) ∧ unit≤(expSumBox v).lo := by
  let P (j : ℕ) (s : ExpSeriesState) := 0<j ∧ s.1.Contains (∑ i ∈ Finset.range j,expSeriesTerm x i) ∧
    s.2.Contains (expSeriesTerm x (j-1)) ∧ 0≤ s.2.lo ∧ unit≤ s.1.lo
  have start : P 1 ⟨one,one⟩ := by
    have oo : one.Contains (1:ℝ) := by simpa [one] using contains_whole 1
    exact ⟨by decide,by simpa [expSeriesTerm] using oo,by simpa [expSeriesTerm] using oo,
      by change (0:ℤ)≤1*unit; simpa using int_unit_pos.le, by change unit≤1*unit; simp⟩
  have step (j : ℕ) (s : ExpSeriesState) (p : P j s) : P (j+1) (expSeriesNext v j s) := by
    obtain ⟨jp,hs,hp,p0,s0⟩ := p
    have p' : (overNat (mul s.2 v) j).Contains (expSeriesTerm x j) := by
      have h := contains_overNat (contains_mul hp hv) jp
      rwa [show expSeriesTerm x (j-1)*x/(j:ℝ)=expSeriesTerm x j by
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
        simpa using (term_succ x n).symm] at h
    have lo := over_lo_nonneg (contains_mul hp hv) (mul_lo_nonneg hp hv p0 low) jp
    refine ⟨by omega,?_,by simpa only [Nat.add_sub_cancel] using! p',lo,?_⟩
    · rw [Finset.sum_range_succ]; exact contains_add hs p'
    · change unit ≤ (add s.1 (overNat (mul s.2 v) j)).lo
      rw [add,valid_of_contains hs,valid_of_contains p']
      exact s0.trans (le_add_of_nonneg_right lo)
  have h := nat_range_invariant P (expSeriesNext v) step 1 56 _ start
  change P 57 _ at h
  unfold expSumBox; rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ⟨h.2.1,h.2.2.2.2⟩

def expSmallBox (v : I) := recipPos (add (expSumBox v) ⟨0,1⟩)

/-- Actual Taylor loop, one-sided unit allowance and reciprocal after reduction. -/
theorem exp_small_contains {v : I} {x : ℝ} (hv : v.Contains x) (low : 0≤v.lo) (bound : x≤1/32) :
    (expSmallBox v).Contains (Real.exp (-x)) := by
  have x0 : 0≤x := (div_nonneg (by exact_mod_cast low) unit_pos.le).trans hv.1
  obtain ⟨hs,lower⟩ := exp_sum_contains hv low
  obtain ⟨e0,e1⟩ := exp_tail_one_unit x0 bound
  let s := ∑ j ∈ Finset.range 57,expSeriesTerm x j
  have er : (⟨0,1⟩:I).Contains (Real.exp x-s) := by
    constructor
    · simpa [I.lower,s,expSeriesTerm] using e0
    · simpa [I.upper,s,expSeriesTerm] using e1
  have h := contains_add hs er
  change (add (expSumBox v) ⟨0,1⟩).Contains (s+(Real.exp x-s)) at h
  rw [add_sub_cancel] at h
  rw [expSmallBox,Real.exp_neg]; apply contains_recipPos h
  rw [add,valid_of_contains hs,valid_of_contains er]
  change 0 < (expSumBox v).lo+0
  have u := int_unit_pos
  omega

end SPA.I

