module
public import SPAnalysis.OrbitPackedSum
import all SPAnalysis.OrbitPackedSum
@[expose] public section


noncomputable section
namespace SPA.Global.PackedMap
open Finset Grid

/-- Coefficient error is measured in units of the stored dyadic grid. -/
def Represents (m : PackedMap) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ j < m.packed.size, ∀ i < m.rows, |A j i - value (coeffInt m j i)| ≤ value m.coeffError

theorem point_map {m : PackedMap} {x : Array ℤ} {out : Array Grid} {A : ℕ → ℕ → ℝ}
    {span : ℕ → ℕ} (width : Widths m span) (coeff : Represents m A) (outcome : mapPoints m x=some out) :
    out.size=m.rows ∧ ∀ i < m.rows, (out[i]!).Contains (∑ j ∈ range x.size,A j i*value x[j]!) := by
  let st := packedSums m x x.size
  by_cases len : x.size=m.packed.size
  · by_cases safe : st.biggest*m.rangeSum<laneBase
    · have good : ¬ (packedSums m x x.size).biggest*m.rangeSum≥laneBase := Nat.not_le.mpr safe
      have sizes : (x.size != m.packed.size)=false := by simp [len]
      simp [mapPoints,sizes,good] at outcome
      let err := m.coeffError*(st.total:ℤ)
      let v (i : ℕ) := readLane st.positive st.negative st.bias i
      have repr : out=(Array.ofFn (fun i : Fin m.rows => ⟨floorShift (v i-err) gridBits, ceilShift (v i+err) gridBits⟩ : Fin m.rows → Grid)) := by
        rw [decoder_eq] at outcome
        rw [←outcome]
        apply Array.ext <;> simp [v,err,st]
      rw [repr]
      refine ⟨Array.size_ofFn,?_⟩
      intro i hi
      rw [getElem!_pos _ _ (by simpa using hi),Array.getElem_ofFn]
      have sum := dot_integer m x width len safe i hi
      change v i=_ at sum
      have tv := (sums_facts m x x.size).total
      let Z := ∑ j ∈ range x.size,A j i*value x[j]!
      have E : |Z-(v i:ℝ)/(gridOne:ℝ)^2| ≤ (err:ℝ)/(gridOne:ℝ)^2 := by
        have round (j : ℕ) (hj : j∈range x.size) :
            |(A j i-value (coeffInt m j i))*value x[j]!| ≤ value m.coeffError*((x[j]!).natAbs:ℝ)/gridOne := by
          rw [abs_mul]
          have term := mul_le_mul_of_nonneg_right (coeff j (len ▸ mem_range.mp hj) i hi) (abs_nonneg (value x[j]!))
          apply term.trans_eq
          simp only [value,abs_div,abs_of_pos grid_pos,Int.cast_abs,Nat.cast_natAbs]
          ring
        have hh := (abs_sum_le_sum_abs (fun j => (A j i-value (coeffInt m j i))*value x[j]!) _).trans
          (sum_le_sum (fun j hj => round j hj))
        apply le_trans _ (hh.trans_eq ?_)
        · apply le_of_eq; congr 1
          rw [sum]; push_cast
          simp only [Z,value,sub_mul,sum_sub_distrib,sum_div]
          congr 1
          apply sum_congr rfl; intro j _
          ring
        · dsimp only [err,st]; rw [tv]; push_cast
          simp only [value,←sum_div,←mul_sum,Nat.cast_natAbs,Int.cast_abs]
          ring
      have p : (2:ℝ)^gridBits=(gridOne:ℝ) := by simp [gridOne]
      have L := div_le_div_of_nonneg_right (floor_bound (v i-err) gridBits) grid_pos.le
      have U := div_le_div_of_nonneg_right (ceil_bound (v i+err) gridBits) grid_pos.le
      rw [p,div_div,←sq,Int.cast_sub,sub_div] at L
      rw [p,div_div,←sq,Int.cast_add,add_div] at U
      change _≤Z ∧ Z≤_
      rw [abs_le] at E
      exact ⟨L.trans (by linarith only [E.1]),(by linarith only [E.2] : Z≤_).trans U⟩
    · have bad : (packedSums m x x.size).biggest*m.rangeSum≥laneBase := Nat.le_of_not_lt safe
      have sizes : (x.size != m.packed.size)=false := by simp [len]
      simp [mapPoints,sizes,bad] at outcome
  · simp [mapPoints,len] at outcome

end SPA.Global.PackedMap
