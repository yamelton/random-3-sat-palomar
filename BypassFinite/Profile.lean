module
public import BypassFinite.Shared
import all BypassFinite.Shared
public import BypassFinite.Spec
import all BypassFinite.Spec
public import BypassLow.Next.Profile
import all BypassLow.Next.Profile
@[expose] public section


/-! The previous nine-column comparison and a one-dimensional bound
on the additional balanced term control the entire interpolated profile. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open ThreeSat.Tree ThreeSat.Polarized ThreeSat.Reference
open scoped NNReal Classical Topology
noncomputable section

namespace BypassFinite

def knot (t : ℝ) : ℝ := (133+64*t)/10000
def ratio (t : ℝ) : ℝ := 1+19/500*t
def delta (t : ℝ) : ℝ := 123/4000*t

def profile (P : Process) (t : ℝ) (j : ℕ) : ℝ :=
  (∫ p, BypassNext.test j p ∂P.data.law) +
  delta t * (∫ p, sharedTest j p ∂P.data.law)

def multiplier (P : Process) (t : ℝ) (j : ℕ) : ℝ :=
  β * profile P t j / BypassNext.hvec j

def envelope (t : ℝ) (j : ℕ) : ℝ :=
  if j = 8 then 10 else if j < 6 then ratio t * BypassNext.hvec j else BypassNext.hvec j

theorem delta_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ delta t := by unfold delta; positivity

theorem shared_mean (P : Process) (j : ℕ) :
    Mean P.data.law (sharedTest j) (∫ p, sharedTest j p ∂P.data.law) := by
  refine Mean.of_int ((integrable_const (1000:ℝ)).mono' ?_ (ae_of_all _ fun p => ?_))
  · exact (show Measurable (sharedTest j) by
      unfold sharedTest BypassNext.target row Polarized.ratio free
      fun_prop).aestronglyMeasurable
  · have h := BypassNext.targ_range (legal (balance p)) j
    rw [sharedTest,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2

theorem profile_nonneg (P : Process) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ profile P t j :=
  add_nonneg ((BypassNext.test_mean P j).nonneg (fun p => (BypassNext.test_mem _ p).1))
    (mul_nonneg (delta_nonneg ht)
      ((shared_mean P j).nonneg (fun p => (BypassNext.targ_range (legal (balance p)) j).1)))

theorem profile_anti (P : Process) {t : ℝ} (ht : 0 ≤ t) : Antitone (profile P t) := by
  intro i j hij
  exact add_le_add
    ((BypassNext.test_mean P j).mono (BypassNext.test_mean P i) (fun p => BypassNext.test_anti p hij))
    (mul_le_mul_of_nonneg_left
      ((shared_mean P j).mono (shared_mean P i) (fun p => BypassNext.targ_anti (legal (balance p)) hij))
      (delta_nonneg ht))

set_option maxHeartbeats 1300000 in
theorem profile_arithmetic {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {j : ℕ} (hj : j ≤ 8) :
    β * B j * (BypassNext.Profile.top j + delta t * sharedLimit j) ≤ envelope t j := by
  interval_cases j <;>
    norm_num [β,B,hi,panel,BypassNext.Profile.top,BypassNext.Profile.budget,
      delta,sharedLimit,sharedPair,envelope,ratio,BypassNext.hvec] <;> linarith only [ht.1,ht.2]

variable {P : Process} [P.data.Bounds] (hs : SharedClaim)
  (hg : Good coarse) (hv : BypassNext.Profile.verify den coarse = true)
  (ha : Reference.Accurate P.data.μ coarse (22/10^11))

include hs hg hv ha

theorem profile_initial {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {j : ℕ} (hj : j ≤ 8) :
    β * B j * profile P t j ≤ envelope t j := by
  have hc : 0 ≤ B j := (moment_nonneg P.data.ν _).trans
    (P.data.caps (j+1) (by omega) (by omega)).2
  have h₀ : (∫ p, BypassNext.test j p ∂P.data.law) ≤ BypassNext.Profile.top j :=
    (BypassNext.Profile.sample_estimate hg ha j).trans
      (add_le_add_right (BypassNext.Profile.price_estimate hg hv hj) _)
  refine le_trans ?_ (profile_arithmetic ht hj)
  exact mul_le_mul_of_nonneg_left
    (add_le_add h₀ (mul_le_mul_of_nonneg_left (hs P j hj) (delta_nonneg ht.1)))
    (mul_nonneg β_pos.le hc)

theorem profile_controls {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∀ j, 0 ≤ multiplier P t j) ∧
    (∀ j, j < 6 → multiplier P t j * B j ≤ ratio t) ∧
    (∀ j, 6 ≤ j → multiplier P t j * moment P.data.ν (j+1) ≤ 1) := by
  refine ⟨fun j => div_nonneg (mul_nonneg β_pos.le (profile_nonneg P ht.1 j))
    (BypassNext.hpos j).le, ?_, ?_⟩
  · intro j hj
    have hu := profile_initial hs hg hv ha ht (show j ≤ 8 by omega)
    rw [envelope, if_neg (by omega : j ≠ 8), if_pos hj] at hu
    rw [multiplier,div_mul_eq_mul_div,div_le_iff₀ (BypassNext.hpos j),mul_right_comm]
    exact hu
  · intro j hj
    rw [multiplier,div_mul_eq_mul_div,div_le_iff₀ (BypassNext.hpos j),one_mul,mul_right_comm]
    rcases lt_or_ge j 8 with jl|jl
    · have h₁ := profile_initial hs hg hv ha ht jl.le
      rw [envelope,if_neg jl.ne,if_neg (not_lt.mpr hj)] at h₁
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (P.data.caps (j+1) (by omega) (by omega)).2 β_pos.le)
        (profile_nonneg P ht.1 j)) h₁
    · have h₈ := profile_initial hs hg hv ha ht (le_refl 8)
      rw [envelope,if_pos rfl] at h₈
      have hb : moment P.data.ν (j+1) ≤ B 8 :=
        (moment_anti P.data.ν (Nat.succ_le_succ jl)).trans
          (P.data.caps (8+1) (by decide) (by decide)).2
      refine le_trans ?_ (h₈.trans (BypassNext.hmin j))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb β_pos.le)
        (profile_anti P ht.1 jl) (profile_nonneg P ht.1 j)
        (mul_nonneg β_pos.le ((moment_nonneg _ _).trans hb))

#print axioms profile_controls

end BypassFinite
