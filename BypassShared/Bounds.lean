module
public import BypassShared.Analytic
import all BypassShared.Analytic
@[expose] public section


/-! The shared test is evaluated on equal fields at their geometric mean.
Independence turns the expectation of the square into the square of the mean. -/
open Set MeasureTheory ThreeSat ThreeSat.Tree ThreeSat.Stability ThreeSat.Polarized
noncomputable section

namespace BypassFinite
open SharedGrid
open ThreeSat.Profile (normal_eq shared_eq)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem balanced_row (p : Pair) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (j : ℕ) :
    row (U (balance p)) (W (balance p)) (1-s) j =
      ThreeSat.Profile.shared s (center p).val j := by
  unfold U W
  rw [normal_eq hs (balance p).1.2 (balance p).2.2]
  exact shared_eq hs (center p).2 j

private theorem balanced_formula (p : Pair) (j : ℕ) :
    sharedTest j p=commonTest j (center p).val := by
  have e (s : ℕ) (h : s≤20) := balanced_row p (par_mem h) j
  rw [sharedTest,BypassNext.target,commonTest,← e 17 (by decide),← e 10 (by decide),← e 0 (by decide)]
  norm_num [parameter]

private theorem balanced_point (p : Pair) (j : ℕ) (hj : j≤8) :
    sharedTest j p≤(sharedPair j).1+(sharedPair j).2*((p.1:ℝ)*p.2) := by
  have E : sharedPair (min j 4)=sharedPair j := by interval_cases j <;> decide
  have ht : sharedTest j p≤ sharedTest (min j 4) p :=
    BypassNext.targ_anti (legal (balance p)) (min_le_left _ _)
  have he : (center p).val^2=(p.1:ℝ)*p.2 :=
    Real.sq_sqrt (mul_nonneg p.1.2.1.le p.2.2.1.le)
  refine ht.trans ?_
  rw [balanced_formula,← E,← he]
  exact uniform (Ioc_subset_Icc_self (center p).property) (by omega)

private theorem balanced_mean (P : Process) (j : ℕ) :
    Mean P.data.law (sharedTest j) (∫ p, sharedTest j p ∂P.data.law) := by
  refine Mean.of_int ((integrable_const (1000:ℝ)).mono' ?_ (ae_of_all _ fun p => ?_))
  · exact (show Measurable (sharedTest j) by
      unfold sharedTest BypassNext.target row ratio free
      fun_prop).aestronglyMeasurable
  · have h := BypassNext.targ_range (legal (balance p)) j
    rw [sharedTest,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2

theorem shared_bound : SharedClaim := by
  intro P inst j hj
  let m := avg P.data.μ
  have av : Mean P.data.μ (fun x : Factor => (x:ℝ)) m :=
    ⟨by simpa using int_factor P.data.μ 1,rfl⟩
  have pos : 0 ≤ m := av.nonneg (fun x => x.2.1.le)
  have top : m≤3079/10000 := by
    have H := P.data.fields.1.2
    norm_num [fu] at H
    exact H
  have sq := pow_le_pow_left₀ pos top 2
  have lim := (Mean.const P.data.law ((sharedPair j).1:ℝ)).add
    ((av.prod av).scale (sharedPair j).2)
  refine ((balanced_mean P j).mono lim (fun p => balanced_point p j hj)).trans ?_
  rw [sharedLimit,← pow_two]
  exact add_le_add_right (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg _)) _

#print axioms shared_bound

end BypassFinite


