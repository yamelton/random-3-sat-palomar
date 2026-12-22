module
public import ThreeSat.Cascade.Guard
import all ThreeSat.Cascade.Guard
public import ThreeSat.Slope.Totals
import all ThreeSat.Slope.Totals
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind


open ThreeSat.Limit (atRate atH sizeD center)


theorem le_maximum {k n : ℕ} (f : ℕ → ℤ) (hk : k < n) :
    f k ≤ maximum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maximum,Array.range_succ,Array.foldl_append]
    change f k ≤ max (maximum n f) (f n)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl | rfl
    · exact le_max_of_le_left (ih hl)
    exact le_max_right _ _

def fees (p : Big) (l : ℕ) := lift (val p l) Slope.unit
def coeff (B : Chart) (i l : ℕ) := lift (signed (beam B l) i) S
def radius (v : Big) (j : ℕ) := lift (val v j) R
def initial (B : Chart) (i l : ℕ) := coeff B i l
def rest (B : Chart) (v : Big) (i l : ℕ) :=
  coeff B (small+i) l * radius v (first+i/2)

theorem fees_le {k l r s : ℕ} (q : Array Big) (hk : k < r) (hl : l < s) :
    fees (get q k) l ≤ fees (maxQ q r s) l := by
  rw [fees,fees,maxQ,val_tab _ hl]
  exact lift_le Slope.unitPos (le_maximum _ hk)

theorem exact_eq (s : ℕ) (a b : Big) :
    Cascade.exact (split s radix a) (extended s b) =
      ∑ l ∈ range s, val a l*val b l := by
  simp only [Cascade.exact,extended,exactDot_eq,oneDot_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  change radix*(val a l*val (b.map (· / radix)) l) + val (b.map (· % radix)) l*val a l =
    val a l*val b l
  have he := split_val (n:=s) radix b l
  change radix*val (b.map (· / radix)) l + val (b.map (· % radix)) l = val b l at he
  rw [← he]
  ring

def cross (B : Chart) (p : Big) (s i j : ℕ) :=
  ∑ l ∈ range s, signed (beam B l) (small+i) * signed (beam B l) (small+j) * val p l

theorem upper_eq {i j m : ℕ} (B : Chart) (s : ℕ) (p : Big)
    (hi : i < more m) (hj : j < more m) :
    Cascade.exact (get (highRows B m s p) i).1 (get (highRows B m s p) j).2 =
      cross B p s i j := by
  simp only [highRows,arr_lookup _ hi,arr_lookup _ hj,upperRow,exact_eq]
  refine sum_congr rfl fun l hl => ?_
  simp only [column,val_tab _ (mem_range.mp hl),mul_assoc]

end ThreeSat.Cascade

