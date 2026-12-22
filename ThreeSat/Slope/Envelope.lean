module
public import SatSlope
import all SatSlope
public import ThreeSat.Tint.Round
import all ThreeSat.Tint.Round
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


theorem Zpos : 0 < (Z:ℝ) := by norm_num [Z]
theorem Ppos : 0 < (P:ℝ) := by norm_num [P]
theorem Lpos : 0 < (L:ℝ) := by norm_num [L]
theorem unitPos : 0 < (unit:ℝ) := by norm_num [unit]

structure HoldsUp (u : Up) (x : ℝ) : Prop where
  bound : x ≤ lift u.top Z
  err : lift u.top Z - x ≤ lift u.err Z

theorem up_ok {v : Box} {x : ℝ} (h : Holds v x) : HoldsUp (up v) x := by
  refine ⟨high h Zpos,?_⟩
  have he := low h Zpos
  have hu : lift (up v).err Z = lift (up v).top Z - lift (v.lo*Z/D) Z := by
    change lift ((up v).top-v.lo*Z/D) Z = _
    rw [lift,Int.cast_sub,sub_div]; rfl
  rw [hu]
  exact sub_le_sub le_rfl he

theorem positive_ok {x : ℤ} (h : lift x R ∈ Icc (-26:ℝ) 0) :
    HoldsUp (positive x) (exp (lift x R)) :=
  up_ok ((show Holds (Box.rat x R) (lift x R) from rat _ (by decide)).exp (by rw [abs_le]; constructor <;> linarith only [h.1,h.2]))

theorem small_ok {i : ℕ} (hi : i < 1024) : Holds (small i) (exp ((i:ℝ)/P)) := by
  have hv := rat (i:ℤ) (show 0<P by decide)
  rw [Int.cast_natCast] at hv
  apply hv.exp
  have hh : (i:ℝ) < 1024 := by exact_mod_cast hi
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Ppos.le),div_le_iff₀ Ppos]
  norm_num [P]
  linarith

theorem large_ok {i : ℕ} (hi : i ≤ 2*maxP/1024) :
    Holds (large i) (exp (((i:ℝ)*1024-(maxP:ℝ))/P)) := by
  have hv := rat ((i:ℤ)*1024-(maxP:ℤ)) (show 0<P by decide)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_ofNat] at hv
  apply hv.exp
  have hh : (i:ℝ) ≤ 832 := by exact_mod_cast (show i ≤ 832 from hi)
  rw [abs_div,abs_of_pos Ppos,div_le_iff₀ Ppos,abs_le]
  norm_num [maxP,P]
  constructor <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) i]

theorem exps_ok {i : ℕ} (hi : i ≤ 2*maxP) :
    HoldsUp (get (exps (2*maxP)) i) (exp (((i:ℝ)-maxP)/P)) := by
  have hl : i/1024 ≤ 2*maxP/1024 := by omega
  have hm := Nat.mod_lt i (by decide : 0 < 1024)
  simp only [exps,arr_lookup _ (Nat.lt_succ_of_le hi),arr_lookup _ (Nat.lt_succ_of_le hl),arr_lookup _ hm]
  have he : (↑(i%1024):ℝ)+1024*↑(i/1024)=i := by exact_mod_cast Nat.mod_add_div i 1024
  have hv := up_ok ((large_ok hl).mul (small_ok hm))
  rw [← exp_add,← add_div,show (↑(i/1024):ℝ)*1024-↑maxP+↑(i%1024)=(i:ℝ)-maxP
    by linarith only [he]] at hv
  exact hv

end ThreeSat.Slope
