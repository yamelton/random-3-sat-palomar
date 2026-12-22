module
public import CertifiedDecision
public import SPAnalysis.OrbitExpTable
import all SPAnalysis.OrbitExpTable
public meta import SPAnalysis.OrbitExpTable
public import SPAnalysis.OrbitDigits
import all SPAnalysis.OrbitDigits
public meta import SPAnalysis.OrbitDigits
@[expose] public section


noncomputable section
namespace SPA.Global.Grid
set_option maxRecDepth 8000

def exponentSum (a : ℕ) : ℕ → ℝ
  | 0 => 0
  | t+1 => exponentSum a t - (digit a t:ℝ)/256^t

private theorem partial_ok (a t : ℕ) (ht : t≤5) :
    0≤(digitProduct a t).lo ∧ (digitProduct a t).Contains (Real.exp (exponentSum a t)) := by
  induction t with
  | zero =>
    exact ⟨(by decide : (0:ℤ)≤gridOne),by simp [digitProduct,exponentSum,Contains,grid_pos.ne']⟩
  | succ t ih =>
    obtain ⟨lo,mem⟩ := ih (by omega)
    have jlt : digit a t < 256 := by rw [digit_eq]; exact Nat.mod_lt _ (by decide)
    obtain ⟨lo',mem'⟩ := expTable_contains t _ (by omega) jlt
    refine ⟨down_nonneg lo lo',?_⟩
    simpa only [digitProduct,exponentSum,sub_eq_add_neg,neg_div,Real.exp_add,←neg_div] using
      pair_product mem mem' lo lo'

private theorem remainder_ok (a : ℕ) :
    0≤gridOne-restBits a ∧
    (⟨gridOne-restBits a,gridOne-restBits a+1⟩ : Grid).Contains (Real.exp (-value (restBits a))) := by
  have hr : 0≤restBits a := by rw [rest_eq]; positivity
  have hb : restBits a < 2^28 := by rw [rest_eq]; exact_mod_cast Nat.mod_lt a (by decide : 0<2^28)
  have G : gridOne=2^60 := rfl
  have h0 : 0≤value (restBits a) := div_nonneg (by exact_mod_cast hr) grid_pos.le
  have h1 : value (restBits a)≤1/(2:ℝ)^32 := by
    unfold value
    rw [div_le_div_iff₀ grid_pos (by positivity)]
    rw [G]; push_cast
    have h : (restBits a:ℝ) ≤ 2^28 := by exact_mod_cast hb.le
    linarith only [h]
  have low := Real.one_sub_le_exp_neg (value (restBits a))
  have hi := Real.abs_exp_sub_one_sub_id_le (x := -value (restBits a)) (by rw [abs_neg,abs_of_nonneg h0]; linarith only [h1])
  have hs := pow_le_pow_left₀ h0 h1 2
  rw [abs_le] at hi
  refine ⟨sub_nonneg.mpr (by rw [G]; omega),?_,?_⟩
  · convert low using 1
    simp only [Int.cast_sub,sub_div,value,div_self grid_pos.ne']
  · change _ ≤ value (gridOne-restBits a+1)
    unfold value at *
    simp only [Int.cast_add,Int.cast_sub,Int.cast_one,add_div,sub_div,div_self grid_pos.ne']
    rw [G] at *; push_cast at *
    nlinarith only [hi.2,hs]

private theorem decomposition_real (a : ℕ) (ha : a < 64*gridOne.toNat) :
    exponentSum a 5 - value (restBits a) = -(a:ℝ)/(gridOne:ℝ) := by
  have h := decompose a ha
  have q : (digit a 0:ℝ)*2^60+(digit a 1:ℝ)*2^52+(digit a 2:ℝ)*2^44+
      (digit a 3:ℝ)*2^36+(digit a 4:ℝ)*2^28+(a%2^28:ℕ)=(a:ℝ) := by exact_mod_cast h
  simp only [exponentSum,value,rest_eq,Int.cast_natCast]
  norm_num [gridOne,gridBits] at *
  linarith only [q]

theorem gridExp_contains (x : ℤ) : (gridExpPoint x).Contains (Real.exp (min (value x) 0)) := by
  let a := (-min x 0).toNat
  have ax : (a:ℤ) = -min x 0 := Int.toNat_of_nonneg (neg_nonneg.mpr (min_le_right _ _))
  have val : min (value x) 0 = -(a:ℝ)/(gridOne:ℝ) := by
    have eqr : (a:ℝ) = -min (x:ℝ) 0 := by exact_mod_cast ax
    unfold value
    rw [eqr,neg_neg]
    rcases le_total x 0 with H|H
    · have h : (x:ℝ)≤0 := by exact_mod_cast H
      rw [min_eq_left h,min_eq_left (div_nonpos_of_nonpos_of_nonneg h grid_pos.le)]
    · have h : 0≤(x:ℝ) := by exact_mod_cast H
      rw [min_eq_right h,min_eq_right (div_nonneg h grid_pos.le),zero_div]
  rw [exp_repr]
  dsimp only
  generalize ha : (-min x 0).toNat = v
  have idv : v=a := ha.symm
  subst v
  split
  · rename_i tail
    change 64*gridOne.toNat≤a at tail
    have capped : -(a:ℝ)/gridOne≤ -64 := by
      rw [div_le_iff₀ grid_pos]
      have cmp : (64:ℝ)*(gridOne:ℝ)≤(a:ℝ) := by
        change 73786976294838206464≤a at tail
        norm_num [gridOne,gridBits]; exact_mod_cast tail
      linarith
    have test : below (expNeg (whole (-64))) (rat 1 (2^60))=true := by record_decision
    have va : ok (expNeg (whole (-64)))=true := by
      have valid := test
      simp only [below,Bool.and_eq_true] at valid
      exact valid.1.1
    have ev := I.contains_expNeg (I.contains_whole (-64)) va
    have res := I.real_lt_of_below ev (I.contains_rat 1 (2^60) (by decide)) test
    rw [val]
    exact ⟨by simp [Real.exp_nonneg],(Real.exp_le_exp.mpr capped).trans (by simpa [gridOne,gridBits] using res.le)⟩
  · rename_i small
    have p := partial_ok a 5 (by decide)
    have r := remainder_ok a
    have h := pair_product p.2 r.2 p.1 r.1
    rw [←Real.exp_add,←sub_eq_add_neg,decomposition_real a (by omega),←val] at h
    exact ⟨by
      rcases le_total (downProduct (digitProduct a 5).lo (gridOne-restBits a)) 0 with H|H
      · rw [max_eq_left H,Int.cast_zero,zero_div]; exact Real.exp_nonneg _
      · rw [max_eq_right H]; exact h.1,
      by
      rcases le_total gridOne (upProduct (digitProduct a 5).hi (gridOne-restBits a+1)) with H|H
      · rw [min_eq_left H,div_self grid_pos.ne']; exact Real.exp_le_one_iff.mpr (min_le_right _ _)
      · rw [min_eq_right H]; exact h.2⟩

theorem gridDamp_contains {g : Grid} {r : ℝ} (hr : g.Contains r) (nr : r≤0) :
    (gridDamp g).Contains (Real.exp r) := by
  have l := (gridExp_contains g.lo).1
  have u := (gridExp_contains g.hi).2
  exact ⟨l.trans (Real.exp_le_exp.mpr ((min_le_left _ _).trans hr.1)),
    (Real.exp_le_exp.mpr (le_min hr.2 nr)).trans u⟩

end SPA.Global.Grid
