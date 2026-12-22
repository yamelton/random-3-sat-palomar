module
public import ThreeSat.Limit.Facts
import all ThreeSat.Limit.Facts
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Limit

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind ThreeSat.Tint

open ThreeSat.Prior


variable {E : Experiment} {U : Process} {P : PriorTable} {h : ℤ}

theorem tax_ok (i k : ℕ) :
    Holds (tax right i k left) (allowed i k) := by
  change Holds (if n k ≤ n i then Prior.weight (read left k)*Prior.weight (read right 0) else 0)
    (if n k ≤ n i then T k 0 * F k 0 else 0)
  rw [coeff_eq]
  split
  · exact (weight_ok _ _).mul (weight_ok _ _)
  exact Enclosure.zero

theorem trivial (E : Experiment) (i j : ℕ) :
    C E i j^2 * (D:ℝ) ≤ D := by
  have he := E.c_range (n i) (l j)
  exact mul_le_of_le_one_left dpos.le (pow_le_one₀ he.1 he.2)

theorem Data.base (s : Data E U P) (hl : atH h ≤ Coordinate.H E.warning) (i j : ℕ) :
    C E i j^2 * (D:ℝ) ≤ (Limit.base P left right h i:ℝ) := by
  let v := collect left.size fun k => tax right i k left
  let z := collect left.size fun k => tax right i k left*readAt P false k 0
  have hv : Holds v (net i) := collect_ok fun k _ => tax_ok i k
  have hz : Holds z (Prior.offset E i) :=
    collect_ok fun k hk => (tax_ok i k).mul (s.table.anchor false hk right_zero)
  have he := atH_ok (Limit.loss h)
  rw [loss_eq] at he
  by_cases hu : 1 ≤ v.lo
  · rw [Limit.base,if_pos hu]
    have hn : 1 ≤ net i*(D:ℝ) := (show (1:ℝ) ≤ v.lo by exact_mod_cast hu).trans hv.low
    have hh := ((he.add hz).quot hv hn).high
    have ht := net_bound s.cal s.prior s.table s.paid hl i j
    rw [mul_comm] at ht
    exact (mul_le_mul_of_nonneg_right ((le_div_iff₀
      (pos_of_mul_pos_left (zero_lt_one.trans_le hn) dpos.le)).mpr ht) dpos.le).trans hh
  rw [Limit.base,if_neg hu]
  exact trivial _ _ _

end ThreeSat.Limit
