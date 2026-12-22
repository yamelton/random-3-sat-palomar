module
public import SPAnalysis.OrbitPackedReal
import all SPAnalysis.OrbitPackedReal
public import SPAnalysis.OrbitGridArith
import all SPAnalysis.OrbitGridArith
public import GlobalAudit.OrbitReference
import all GlobalAudit.OrbitReference
@[expose] public section


noncomputable section
namespace SPA.Global.Reference
open PackedMap Grid Finset

theorem pieces_eq (p i : ℕ) : pieces p i=lane laneBase p i := by
  simp only [pieces,lane,laneBase,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]

private theorem fold_cap (p : ℕ → ℕ) (xs : List ℕ) (base : ℕ) :
    ∀ j∈xs,p j≤xs.foldl (fun v i => max v (p i)) base := by
  have main (b : ℕ) (ys : List ℕ) : b≤ys.foldl (fun v i => max v (p i)) b := by
    induction ys generalizing b with
    | nil => rfl
    | cons y ys ih => exact (le_max_left _ _).trans (ih _)
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact (le_max_right _ _).trans (main _ _)
    · exact ih _ j h

theorem reference_map {m : PackedMap} {nr nc : ℕ} {f : ℕ → ℕ → I} {A : ℕ → ℕ → ℝ}
    (run : mapTest m nr nc f=true)
    (sound : ∀ j < nc,∀ i < nr,(f j i).Contains (A j i)) :
    m.rows=nr ∧ m.packed.size=nc ∧ Widths m (span m) ∧ Represents m A := by
  simp only [mapTest,Bool.and_eq_true,decide_eq_true_eq] at run
  obtain ⟨⟨⟨⟨rows,cols⟩,_⟩,terms⟩,size⟩ := run
  have atCol (j : ℕ) (hj : j < nc) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp terms j (List.mem_range.mpr hj))
  refine ⟨rows,cols,⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    have sz := of_decide_eq_true (atCol j (cols ▸ hj)).1
    simpa only [Nat.shiftLeft_eq,one_mul,pow_mul,laneBase,rows] using sz
  · intro j hj i hi
    rw [coeffDigit,←pieces_eq]
    exact fold_cap (pieces m.packed[j]!) _ _ i (List.mem_range.mpr hi)
  · rw [cols]
    have eqn (n : ℕ) : ((List.range n).map (span m)).sum=∑ j ∈ Finset.range n,span m j := by
      induction n with
      | zero => simp
      | succ n ih => simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,Finset.sum_range_succ,ih]
    simpa only [eqn] using size
  · intro j hj i hi
    have jj := cols ▸ hj
    have ii := rows ▸ hi
    have ok := List.all_eq_true.mp (atCol j jj).2 i (List.mem_range.mpr ii)
    simp only [entryFits,Bool.and_eq_true,decide_eq_true_eq] at ok
    let c := coeffInt m j i
    have cp : Int.ofNat (pieces m.packed[j]! i)+m.shifts[j]! = c := by simp only [c,coeffInt,coeffDigit,pieces_eq]; rfl
    rw [cp] at ok
    have a := sound j jj i ii
    have outer : (toFine (⟨c-m.coeffError,c+m.coeffError⟩ : Grid)).Contains (A j i) :=
      ⟨(div_le_div_of_nonneg_right (by exact_mod_cast ok.2.1) I.unit_pos.le).trans a.1,
        a.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast ok.2.2) I.unit_pos.le)⟩
    have box := fine_iff.mp outer
    change value (c-m.coeffError)≤A j i ∧ A j i≤value (c+m.coeffError) at box
    rw [value_add c _,value_sub c _] at box
    change |A j i-value c|≤_
    rw [abs_le]; constructor <;> linarith only [box.1,box.2]

end SPA.Global.Reference
