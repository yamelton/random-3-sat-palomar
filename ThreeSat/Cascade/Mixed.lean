module
public import SatCondense
import all SatCondense
public import ThreeSat.Cascade.High
import all ThreeSat.Cascade.High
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


def stretch (B : Chart) (v : Big) (j l : ℕ) :=
  coeff B j l * radius v (j/2)

def unpack (T : Block) (i j : ℕ) := lift (item T i j) denom

def tail (T : Block) (i j : ℕ) := unpack T i (small+j)

theorem column_round (B : Chart) (v : Big) (i j l : ℕ) :
    |coeff B i l * stretch B v j l - lift (pairColumn B v i j l) bits| ≤ 1/(bits:ℝ) := by
  rw [pairColumn,abs_sub_comm]
  refine Eq.trans_le ?_ (lift_round
    (signed (beam B l) i * signed (beam B l) j * val v (j/2)) (show (0:ℝ)<↑cut by norm_num [cut,R,S,bits])
    (show (0:ℝ)<↑bits by norm_num [bits]))
  congr 2
  norm_num [coeff,stretch,radius,lift,cut,R,S,bits]
  ring

variable {i j m s : ℕ}

theorem mixed_entry (B : Chart) (v q : Big) (hi : i < small) (hj : j < small+more m) :
    unpack (mixed (sheets B s m v) m q) i j =
      ∑ l ∈ range s, 2*fees q l * lift (pairColumn B v i j l) bits := by
  simp only [unpack,item,mixed,arr_lookup _ hi,val_tab _ hj,sheets,arr_lookup _ hj,
    dot_eq,lift,Int.cast_mul,Int.cast_sum,mul_sum,sum_div]
  refine sum_congr rfl fun l hl => ?_
  rw [row_val _ (mem_range.mp hl)]
  simp only [pack,fees,lift,denom,Int.cast_mul,Int.cast_ofNat]
  ring

def Exact (q : Big) (s : ℕ) := ∀ l < s, fees q l ∈ Icc (0:ℝ) 1

theorem mixed_close (B : Chart) (v : Big) {q : Big} (hq : Exact q s)
    (hs : s ≤ 12000) (hi : i < small) (hj : j < small+more m) :
    |mixedForm s (fees q) (initial B) (stretch B v) i j -
      unpack (mixed (sheets B s m v) m q) i j| ≤ err := by
  rw [mixed_entry B v q hi hj,mixedForm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply (sum_le_sum (g:=fun _ => 2*(1/(bits:ℝ))) ?_).trans
  · rw [sum_const,card_range,nsmul_eq_mul]
    have hn : (s:ℝ) ≤ 12000 := by exact_mod_cast hs
    exact (mul_le_mul_of_nonneg_right hn (by norm_num [bits])).trans (by norm_num [err,bits])
  intro l hl
  obtain ⟨hl₀,hl₁⟩ := hq l (mem_range.mp hl)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*fees q l)]
  exact mul_le_mul (by linarith only [hl₁]) (column_round B v i j l)
    (abs_nonneg _) (by norm_num)

end ThreeSat.Cascade
