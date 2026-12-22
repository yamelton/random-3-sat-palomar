module
public import ThreeSat.Polarized.Comparison
import all ThreeSat.Polarized.Comparison
@[expose] public section


/-! The two auxiliary inverse moments used in the one-dimensional
coordinate for a calibrated experiment. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Coordinate

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized


def inv (E : Experiment) := ∫ p, xGap p ∂E.law
def rootWeight (p : Point) := √(xGap p)
def mass (E : Experiment) := ∫ p, x p * rootWeight p ∂E.law

theorem inv_sum (E : Experiment) : HasSum E.b (inv E) :=
  positive_sum E.b_mean (fun _ p => pow_nonneg (xr p).1 _) E.finite
    (fun p => hasSum_geometric_of_lt_one (xr p).1 (xr p).2)

theorem inv_sum' (E : Experiment) (k : ℕ) :
    HasSum (fun i => E.b (i+k)) (inv E - ∑ i ∈ range k, E.b i) :=
  (hasSum_nat_add_iff (f:=E.b) k).mpr (by rw [sub_add_cancel]; exact inv_sum E)

theorem b_zero (E : Experiment) : E.b 0 = 1 := by
  simpa using (E.b_mean 0).eq.symm

theorem inv_pos (E : Experiment) : 1 ≤ inv E := by
  simpa [b_zero] using sum_le_hasSum (f:=E.b) (range 1) (fun i _ =>
    (moment_nonneg _ _ : 0 ≤ E.b i)) (inv_sum E)

theorem inv_sub (E : Experiment) :
    HasSum (fun i => E.b (i+1)) (inv E-1) := by simpa [b_zero] using inv_sum' E 1

variable {E : Experiment} {P : Process} (hp : E.prior = P.data.ν)
include hp
theorem inverse : inv E ≤ 14/3 := by
  have hh := P.data.inv
  rw [← hp,Experiment.prior,integral_map measurable_fst.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))] at hh
  exact hh

theorem moment_high [P.data.Bounds] (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 52) : E.b j ≤ hi j := by
  rw [Experiment.b,hp]; exact (P.data.caps _ hl hu).2

theorem pair_inverse [P.data.Bounds] : inv E.warning - 1 ≤ 8/10 := by
  have ha := inv_sum' E 6
  have hb := inv_sum' E.warning 6
  simp only [Experiment.warning,Experiment.power_b] at hb
  have hs : inv E.warning - ∑ i ∈ range 6, E.b i^2 ≤
      (hi 6:ℝ)*(inv E-∑ i ∈ range 6, E.b i) := by
    refine hasSum_le (fun i => ?_) hb (ha.mul_left _)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((moment_anti E.prior (Nat.le_add_left 6 i)).trans
      (moment_high hp 6 (by decide) (by decide))) (moment_nonneg _ _)
  have hc : ∑ i ∈ range 6, E.b i^2 ≤ 1 + ∑ j ∈ range 5, (hi (j+1):ℝ)^2 := by
    rw [show 6=5+1 by rfl,sum_range_succ',b_zero,one_pow,add_comm]
    apply add_le_add_right
    refine sum_le_sum fun j hj => ?_
    have := mem_range.mp hj
    exact pow_le_pow_left₀ (show 0 ≤ E.b (j+1) from moment_nonneg _ _)
      (moment_high hp (j+1) (by omega) (by omega)) 2
  have ht : 1 + ∑ j ∈ range 5, (hi (j+1):ℝ)^2 ≤ 14/10 := by
    norm_num [Finset.sum_range_succ,hi,panel]
  have hw : (hi 6:ℝ) ≤ 101/1000 := by norm_num [hi,panel]
  have he : 1 ≤ ∑ i ∈ range 6, E.b i := by
    simpa [b_zero] using (sum_le_sum_of_subset_of_nonneg (f:=E.b)
      (range_mono (by decide : 1 ≤ 6)) (fun i _ _ => (moment_nonneg _ _ : 0 ≤ E.b i)))
  have hn := ha.nonneg fun i => moment_nonneg _ _
  linarith only [hs,hc,ht,inverse hp,he,mul_le_mul_of_nonneg_right hw hn]

omit hp

theorem root_le (p : Point) : rootWeight p ≤ xGap p := by
  have hu : 1 ≤ xGap p := (one_le_inv₀ (xp p)).mpr (sub_le_self _ (xr p).1)
  exact (Real.sqrt_le_iff.mpr ⟨(xg p).le,by nlinarith⟩)

theorem root_int (E : Experiment) : Integrable rootWeight E.law := by
  refine E.finite.mono' (Measurable.aestronglyMeasurable (by unfold rootWeight; fun_prop))
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rootWeight p from sqrt_nonneg _)]
  exact root_le p

theorem mass_mean (E : Experiment) : Mean E.law (fun p => x p * rootWeight p) (mass E) := by
  refine Mean.of_int <| (root_int E).mono' (Measurable.aestronglyMeasurable
    (by unfold rootWeight; fun_prop)) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (xr p).1 (show 0 ≤ rootWeight p from sqrt_nonneg _))]
  exact mul_le_of_le_one_left (sqrt_nonneg _) (xr _).2.le

theorem gap_identity (p : Point) : xGap p-1 = x p * xGap p := by
  rw [xGap]
  field_simp [(xp p).ne']
  ring

theorem mass_bound (E : Experiment) : mass E ≤ E.b 1 + (inv E - 1)/4 := by
  refine (mass_mean E).mono ((E.b_mean 1).add
    (((Mean.of_int E.finite).sub (Mean.const E.law 1)).div 4)) ?_
  intro p
  rw [pow_one,gap_identity]
  have hh : rootWeight p^2 = xGap p := Real.sq_sqrt (xg p).le
  nlinarith only [mul_nonneg (xr p).1 (sq_nonneg (rootWeight p-2)),
    congrArg (fun y => x p*y) hh]

include hp in
theorem pair_mass [P.data.Bounds] : mass E.warning ≤ 4/10 := by
  have ha := moment_high hp 1 (by decide) (by decide)
  have hh : E.b 1 ≤ 43/100 := ha.trans (by norm_num [hi,panel])
  have he := mass_bound E.warning
  rw [Experiment.warning,Experiment.power_b] at he
  have hw := pair_inverse hp
  unfold Experiment.warning at hw ⊢
  norm_num only at he
  linarith only [he,hw,pow_le_pow_left₀ (show 0 ≤ E.b 1 from moment_nonneg _ _) hh 2]

end ThreeSat.Coordinate
