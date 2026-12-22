module
public import ThreeSat.Alarm.Layer
import all ThreeSat.Alarm.Layer
@[expose] public section


/-! From decay in the infinite process to a single finite peeling
depth that works for all sufficiently late approximations. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant

open MeasureTheory ThreeSat.Limits ThreeSat.Tree ThreeSat.Stability

variable {S : ℕ → Scheme} {r B τ : ℝ} {T : Process} {L : Branch T} {k : ℕ}


open ThreeSat.Path

theorem finite_peel {S : Scheme} (hb : Bounded S B) (k n : ℕ) {t : ℝ} (ht : 0 < t) :
    (S.build n).avg true (demand (S.H n) act k) ≤ t*flagged S n true k 0 + 5/t := by
  refine (avg_le _ _ _).trans (le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((S.estimate_cap true n).trans (hb.cap _)) ht.le)))
  rw [flagged,← Law.E_scale,← Law.E_div,← Law.E_add]
  apply Law.E_mono; intro x
  refine clipped ht (admissible _ _ _ _) (ip _) (z := 1-prediction S n true x)
    (by rw [invGap,inv_inv]; exact le_rfl) ?_
  rw [multiplier,pow_zero,one_mul]; exact le_rfl

theorem peels_of_standard (h : Family S r B τ) (hs : Standard S T) : peels S := by
  intro a ha'
  let t := 10/a
  have ht : 0 < t := by unfold t; positivity
  have hz : 5/t < a := by
    unfold t; rw [div_div_eq_mul_div]; linarith
  have he : Tendsto (fun k => t*mass (layer T k) 0 + 5/t) atTop (𝓝 (5/t)) := by
    simpa only [mass,pow_zero,one_mul,mul_zero,zero_add,Branch.D] using
      ((support_vanish T).const_mul t).add_const (5/t)
  obtain ⟨k,hk⟩ := (he.eventually_lt_const hz).exists
  refine ⟨k,?_⟩
  have hh := (((follows h hs k 0).const_mul t).add_const (5/t)).eventually_le_const hk
  exact hh.mono fun n hn => (finite_peel (h.bounded n) k n ht).trans hn

theorem lower (h : Family S r B τ) (hs : Standard S T) (hf : Binary.ScalarBound S) :
    r ≤ OAI.FixedClauseThreshold.limitingCenter 3 :=
  Binary.lower h (peels_of_standard h hs) hf

end ThreeSat.Alarm


