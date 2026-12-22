module
public import Direct.Exponential
import all Direct.Exponential
@[expose] public section


/-! Associate a finite probability law to the counts. All unused
probability is put at zero and the zeroth moment remains one. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.RationalTest

open ThreeSat.Upper (moments row response signMoment gapMoment signedChoose Trial)
open OAI.FixedClauseThreshold (limitingCenter)
open Random3SAT.Direct

open OAI.DilutedSpinGlass

namespace Grid
variable (G : Grid)

def weight (i : Fin (G.k+1)) : ℝ := (G.count i:ℝ)/(G.d+1)

theorem weight_nonneg (i) : 0 ≤ G.weight i := by
  unfold weight
  positivity

theorem mass_le (hv : G.valid) : ∑ i, G.weight i ≤ 1 := by
  unfold weight
  rw [← sum_div,div_le_one (by positivity)]
  unfold valid at hv
  exact_mod_cast hv

def distribution (hv : G.valid) : FiniteLaw (Option (Fin (G.k+1))) where
  weight := fun i => i.elim (1-∑ j, G.weight j) G.weight
  nonneg := by
    rintro (_|i)
    · exact sub_nonneg.mpr (G.mass_le hv)
    exact G.weight_nonneg i
  total := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _

def data (hv : G.valid) : Trial (Option (Fin (G.k+1))) where
  law := G.distribution hv
  x := fun i => i.elim 0 (ThreeSat.Upper.point G.k)
  unit := by
    rintro (_|i)
    · exact ⟨le_rfl,zero_le_one⟩
    exact ThreeSat.Upper.point_unit _ _

def M (i : ℕ) : ℝ := G.m i

theorem M_zero : G.M 0 = 1 := by simp [M,m]

theorem M_succ (j : ℕ) :
    G.M (j+1) = ∑ i, G.weight i * (ThreeSat.Upper.point G.k i)^(j+1) := by
  simp [M,m,Rat.cast_sum,weight,ThreeSat.Upper.point]

theorem moments_eq (hv : G.valid) : (G.data hv).moment = G.M := by
  funext j
  cases j with
  | zero =>
    rw [M_zero]
    simp [Trial.moment]
  | succ j =>
    rw [M_succ,Trial.moment,FiniteLaw.expect,Fintype.sum_option]
    simp [data,distribution]

theorem M_nn (hv : G.valid) (j : ℕ) : 0 ≤ G.M j := by
  rw [← G.moments_eq hv]
  exact Trial.moment_nonneg _ _

theorem coeff_cast (i j : ℕ) : (coeff i j:ℝ) = signedChoose i j := by
  simp [coeff,signedChoose]

theorem gap_cast (j : ℕ) : (G.gap j:ℝ) = gapMoment G.M j := by
  simp only [gap,M,gapMoment,row,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,coeff_cast]

theorem gap_le (hv : G.valid) (j : ℕ) : (G.gap j:ℝ) ≤ 1 := by
  rw [gap_cast,← G.moments_eq hv]
  have h := ((G.data hv).gap_unit j).2
  rwa [ThreeSat.Upper.trial_gap] at h

end Grid

end Random3SAT.RationalTest
