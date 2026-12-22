module
public import ThreeSat.Slope.Kernel
import all ThreeSat.Slope.Kernel
public import ThreeSat.Slope.Envelope
import all ThreeSat.Slope.Envelope
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint


theorem ratio_nonneg (h : ℝ) : 0 ≤ ratio h := by
  simpa only [slope_ratio,exp_zero,one_mul] using slope_pos 0 (0-h)

theorem gamma_ok {i : ℕ} (hi : i ≤ maxH) :
    ratio (i/L) ≤ lift (gamma i) Z := by
  by_cases hz : i = 0
  · subst i
    simp [gamma,lift,ratio,Zpos.ne']
  let t := (i:ℝ)/L
  have ht : 1/1024 ≤ t := by
    have hu : (1:ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hz
    unfold t; rw [le_div_iff₀ Lpos]; norm_num [L]; omega
  have hu : t ≤ 52 := by
    unfold t; rw [div_le_iff₀ Lpos]
    norm_num [L]; exact (show i ≤ 53248 from hi)
  have he : Holds (Box.rat i L) t := by
    simpa only [Int.cast_natCast] using rat i (show 0<L by decide)
  have hx := he.neg.exp (by rw [abs_le]; constructor <;> linarith only [ht,hu])
  have hy := (Enclosure.one.sub ((Enclosure.one.add he).mul hx)).scale 2
  rw [Int.cast_ofNat,mul_comm _ (2:ℝ)] at hy
  have hd : 1 ≤ (t*t)*D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_self_le_mul_self (by norm_num) ht) dpos.le)
    norm_num [D]
  have hw := up_ok (hy.quot (he.mul he) hd)
  rw [gamma,if_neg hz,ratio,if_neg (by change t ≠ 0; linarith only [ht]),sq]
  exact hw.bound

def canonical := guide (2*maxP) maxH

theorem exp_table {p : ℤ} (hp : lift p P ∈ Icc (-26:ℝ) 26) :
    HoldsUp (get canonical.exp (p+maxP).toNat) (exp (lift p P)) := by
  have hv : -26*P ≤ p ∧ p ≤ 26*P := by
    constructor
    · exact_mod_cast (le_div_iff₀ Ppos).mp hp.1
    exact_mod_cast (div_le_iff₀ Ppos).mp hp.2
  have ht : (maxP:ℤ) = 26*P := by decide
  have hu : (0:ℤ) ≤ p+(maxP:ℤ) := by omega
  have he := exps_ok (i:=(p+(maxP:ℤ)).toNat) (by omega)
  have ht' : (↑(p+(maxP:ℤ)).toNat : ℝ) = (p:ℝ) + ↑maxP := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hu,Int.cast_add,Int.cast_natCast]
  rw [ht',add_sub_cancel_right] at he
  rw [canonical,guide,lift]
  dsimp only
  exact he

theorem curve_table {j : ℕ} (hj : j ≤ maxH) :
    ratio (j/L) ≤ lift (val canonical.curve j) Z := by
  rw [canonical,guide,val_tab _ (Nat.lt_succ_of_le hj)]
  exact gamma_ok hj

end ThreeSat.Slope
