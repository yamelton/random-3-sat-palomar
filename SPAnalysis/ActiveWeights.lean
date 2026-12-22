module
public import SPAnalysis.FiveGramInput
import all SPAnalysis.FiveGramInput
@[expose] public section


noncomputable section
open SurveyPropagation
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

def inputUpper (b : MomentBounds) (C : ℝ) (i : ℕ) : ℝ :=
  if i<headSize then b.upper[i]!.upper else (C-1)/(2*((i:ℝ)+1))

theorem capped_input_upper {k : ℕ} {b : MomentBounds} {x : SurveyPropagation.Law}
    (hx : MomentInput k b x) {C : ℝ} (inv : inverseMoment x≤C) (i : ℕ) :
    SurveyPropagation.moment x (i+1) ≤ inputUpper b C i := by
  by_cases inside : i<headSize
  · rw [inputUpper,if_pos inside]
    exact (hx.head i inside).2.2.2.2.trans (hx.head i inside).2.1.2
  · rw [inputUpper,if_neg inside]
    have p : 0 < i := lt_of_lt_of_le (by decide : 0<headSize) (le_of_not_gt inside)
    exact (simple_inverse_moment x hx.inverse i p).trans (div_le_div_of_nonneg_right (sub_le_sub_right inv _) (by positivity))

def excessAt (ds : Box) (i : ℕ) : ℝ := if i<ds.size then ds[i]!.upper else 0

theorem checked_weight_bound {k : ℕ} {b : MomentBounds} {A tau : I} {ds : Box}
    (block : positiveBlock k b A tau=some ds) {α τ C : ℝ} (ha : A.Contains α) (hp : 0≤α)
    (ht : tau.Contains τ) (hc : b.cap.Contains C) (c1 : 1≤C) (i : ℕ)
    (head : ∀ j<headSize,ok b.upper[j]! = true) :
    α*(inputUpper b C i)^(k-2) ≤ τ + if i<ds.size then excessAt ds i else 0 := by
  obtain ⟨tail,facts,_,_⟩ := positive_block_facts k b A tau ds block
  by_cases inside : i<headSize
  · rw [inputUpper,if_pos inside]
    have elem := I.contains_sub (I.contains_mul ha (I.contains_powI (I.upper_mem (head i inside)) (k-2))) ht
    change (excessBox k b A tau i).Contains (α*b.upper[i]!.upper^(k-2)-τ) at elem
    by_cases kept : i<ds.size
    · have row := (facts.kept i kept).1
      rw [if_pos kept,excessAt,if_pos kept,row,upperPt,facts.valid i inside]
      change _≤τ+(excessBox k b A tau i).upper
      linarith only [elem.2]
    · rw [if_neg kept,add_zero]
      have b0 := facts.skipped i (le_of_not_gt kept) inside
      have neg : (excessBox k b A tau i).upper≤0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast b0) I.unit_pos.le
      linarith only [elem.2,neg]
  · have out : ¬i<ds.size := fun h => inside (h.trans_le facts.size)
    rw [inputUpper,if_neg inside,if_neg out,add_zero]
    let U := (C-1)/(2*((headSize:ℝ)+1))
    have one' : one.Contains (1:ℝ) := by simpa [one] using I.contains_whole 1
    have hU : (overNat (sub b.cap one) (2*(headSize+1))).Contains U := by
      simpa [U] using I.contains_overNat (I.contains_sub hc one') (by decide : 0<2*(headSize+1))
    have incl := I.contains_mul ha (I.contains_powI hU (k-2))
    have cmp := of_decide_eq_true (Bool.and_eq_true_iff.mp tail).2
    have p : (mul A (powI (overNat (sub b.cap one) (2*(headSize+1))) (k-2))).upper≤tau.lower :=
      div_le_div_of_nonneg_right (by exact_mod_cast cmp) I.unit_pos.le
    have le : (headSize:ℝ) ≤ i := by exact_mod_cast le_of_not_gt inside
    have lu : (C-1)/(2*((i:ℝ)+1))≤U := div_le_div_of_nonneg_left (sub_nonneg.mpr c1) (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr c1) (by positivity)) lu _) hp).trans
      (incl.2.trans (p.trans ht.1))

theorem excess_positive {k : ℕ} {b : MomentBounds} {A tau : I} {ds : Box}
    (block : positiveBlock k b A tau=some ds) {i : ℕ} (hi : i<ds.size) : 0<excessAt ds i := by
  obtain ⟨member,pos⟩ := active_points block i hi
  rw [excessAt,if_pos hi]
  exact (div_pos (by exact_mod_cast pos : (0:ℝ)<ds[i]!.lo) I.unit_pos).trans_le (member.1)

theorem excess_nonnegative {k : ℕ} {b : MomentBounds} {A tau : I} {ds : Box}
    (block : positiveBlock k b A tau=some ds) (i : ℕ) : 0≤excessAt ds i := by
  by_cases h : i<ds.size
  · exact (excess_positive block h).le
  · simp [excessAt,h]

end SPA.Global
