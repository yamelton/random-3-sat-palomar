module
public import SPAnalysis.OrbitDecoder
import all SPAnalysis.OrbitDecoder
public import SPAnalysis.OrbitExpTable
import all SPAnalysis.OrbitExpTable
@[expose] public section


namespace SPA.Global.PackedMap
open Finset

def posPart (v : ℤ) := if v>0 then v.natAbs else 0
def negPart (v : ℤ) := if v<0 then v.natAbs else 0

theorem parts_sub (v : ℤ) : (posPart v:ℤ)-(negPart v:ℤ)=v := by
  simp only [posPart,negPart]
  split_ifs <;> omega

theorem encode_digits (B n p : ℕ) :
    encode B n (fun i => lane B p i)=p%B^n := by
  induction n generalizing p with
  | zero => simp [encode,Nat.mod_one]
  | succ n ih =>
    have next : (fun i => lane B p (i+1))=(fun i => lane B (p/B) i) := by
      funext i
      simp only [lane,pow_succ',Nat.div_div_eq_div_mul]
    rw [encode,next,ih,pow_succ',Nat.mod_mul]
    simp [lane]

structure SumFacts (m : PackedMap) (x : Array ℤ) (n : ℕ) : Prop where
  pos : (packedSums m x n).positive=∑ j ∈ range n,m.packed[j]!*posPart x[j]!
  neg : (packedSums m x n).negative=∑ j ∈ range n,m.packed[j]!*negPart x[j]!
  bias : (packedSums m x n).bias=∑ j ∈ range n,x[j]!*m.shifts[j]!
  total : (packedSums m x n).total=∑ j ∈ range n,(x[j]!).natAbs
  biggest : ∀ j < n,(x[j]!).natAbs≤(packedSums m x n).biggest

theorem sums_facts (m : PackedMap) (x : Array ℤ) (n : ℕ) : SumFacts m x n := by
  induction n with
  | zero => constructor <;> simp [packedSums]
  | succ n h =>
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [sum_range_succ]; by_cases hp : x[n]!>0 <;> simp only [packedSums,posPart,h.pos,if_pos,if_neg,hp,not_false_eq_true,mul_zero,add_zero]
    · rw [sum_range_succ]; by_cases hp : x[n]!<0 <;> simp only [packedSums,negPart,h.neg,if_pos,if_neg,hp,not_false_eq_true,mul_zero,add_zero]
    · rw [sum_range_succ]; exact congrArg (·+_) h.bias
    · rw [sum_range_succ]; exact congrArg (·+_) h.total
    · intro j hj
      by_cases eqn : j=n
      · subst j; exact le_max_right _ _
      · exact (h.biggest j (by omega)).trans (le_max_left _ _)

def coeffDigit (m : PackedMap) (j i : ℕ) := lane laneBase (m.packed[j]!) i
def coeffInt (m : PackedMap) (j i : ℕ) : ℤ := (coeffDigit m j i:ℤ)+m.shifts[j]!

structure Widths (m : PackedMap) (span : ℕ → ℕ) : Prop where
  fits : ∀ j < m.packed.size,m.packed[j]! < laneBase^m.rows
  cap : ∀ j < m.packed.size, ∀ i < m.rows, coeffDigit m j i ≤ span j
  sum : (∑ j ∈ range m.packed.size,span j)≤ m.rangeSum

theorem dot_integer (m : PackedMap) (x : Array ℤ) {span : ℕ → ℕ} (w : Widths m span)
    (len : x.size=m.packed.size) (safe : (packedSums m x x.size).biggest*m.rangeSum<laneBase)
    (i : ℕ) (hi : i < m.rows) :
    let s := packedSums m x x.size
    readLane s.positive s.negative s.bias i=∑ j ∈ range x.size, coeffInt m j i*x[j]! := by
  let s := packedSums m x x.size
  have ft := sums_facts m x x.size
  have checked (v : ℕ → ℕ) (vv : ∀ j < x.size, v j≤ s.biggest) :
      lane laneBase (∑ j ∈ range x.size, m.packed[j]!*v j) i=∑ j ∈ range x.size, coeffDigit m j i*v j := by
    have eqn := dot_no_carry (B:=laneBase) (by decide) v (coeffDigit m) span
      (n:=m.rows) (cols:=x.size) (fun j hj => w.cap j (len ▸ hj)) vv
      ((Nat.mul_le_mul_left s.biggest (len ▸ w.sum)).trans_lt safe) i hi
    convert eqn using 2
    apply sum_congr rfl; intro j hj
    unfold coeffDigit; rw [encode_digits,Nat.mod_eq_of_lt (w.fits j (len ▸ mem_range.mp hj))]
  have pos := checked (fun j => posPart x[j]!) (fun j hj => le_trans (by simp [posPart]; split <;> omega) (ft.biggest j hj))
  have neg := checked (fun j => negPart x[j]!) (fun j hj => le_trans (by simp [negPart]; split <;> omega) (ft.biggest j hj))
  dsimp only
  rw [read_eq,ft.pos,ft.neg,ft.bias,pos,neg]
  push_cast
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [←mul_sub,parts_sub,coeffInt]
  ring

end SPA.Global.PackedMap
