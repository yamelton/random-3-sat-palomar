module
public import ThreeSat.Model.Flux
import all ThreeSat.Model.Flux
public import ThreeSat.Model.Regime
import all ThreeSat.Model.Regime
@[expose] public section


/-!
Cost of planting in finite-test form. A filter limit of empirical
arrays is tested through the mean colour vector and the local update
against each bounded Lipschitz observable of a posterior. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


theorem sq_markov {A : Type} (P : Law A) (f : A → ℝ) {r : ℝ} (hr : 0 < r)
    {s : A → Prop} (h : ∀ x, s x → r ≤ |f x|) :
    r^2 * P.mass s ≤ P.E (fun x => f x ^ 2) := by
  rw [Law.mass,← Law.E_scale]
  apply Law.E_mono
  intro x
  by_cases hs : s x
  · rw [ind_true hs,mul_one,← sq_abs (f x)]
    exact pow_le_pow_left₀ hr.le (h x hs) _
  · rw [ind_false hs,mul_zero]
    exact sq_nonneg _

namespace Template
variable (T : Template)

def mixError (ε : ℝ) (a : T.L.A) (i : ℕ) :=
  ∑ j : T.L.Pattern a, |T.L.conditional i j ε - T.L.conditional i j 0| *
    (T.starRequest j).bound
def needError (ε : ℝ) (k : T.P.K) :=
  ∑ a, ∑ i ∈ T.L.all a, |T.socketFee a i k| * T.mixError ε a i

theorem mix_diff (ε : ℝ) (a : T.L.A) (i : ℕ) (ψ : T.Test) (Q : T.Array) :
    |T.mixAt ε a i ψ Q - T.mixAt 0 a i ψ Q| ≤ T.mixError ε a i := by
  rw [mixAt,mixAt,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((T.starRequest j).toRequest.update_bound Q _ ψ.bound) (abs_nonneg _)

theorem gap_diff (ε : ℝ) (k : T.P.K) (ψ : T.Test) (Q : T.Array) :
    |T.gap 0 k ψ Q - T.gap ε k ψ Q| ≤ T.needError ε k := by
  rw [gap,gap,sub_sub_sub_cancel_left,need,need,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (T.mix_diff _ _ _ _ _) (abs_nonneg _)

theorem need_zero (k : T.P.K) :
    Tendsto (fun ε => T.needError ε k) (𝓝[>] 0) (𝓝 0) := by
  have H : Continuous (fun ε => T.needError ε k) := by
    refine continuous_finset_sum _ (fun a _ => continuous_finset_sum _ fun i _ =>
      continuous_const.mul (continuous_finset_sum _ fun j _ => ?_))
    exact ((T.L.conditional_cont i j).sub continuous_const).abs.mul continuous_const
  have he := H.tendsto 0
  have hh : T.needError 0 k = 0 := by simp [needError,mixError]
  rw [hh] at he
  exact he.mono_left nhdsWithin_le_nhds

theorem regime_square (f : ℝ → T.Array → ℝ)
    (h : ∀ ε : ℝ, ∀ W : Window T.C, T.Runs W ε →
      Tendsto (fun b => (T.randomArray W b).E fun Q => f ε Q ^ 2) atTop (𝓝 0))
    {err : ℝ → ℝ} (ht : Tendsto err (𝓝[>] 0) (𝓝 0))
    (hf : ∀ ε Q, |f 0 Q - f ε Q| ≤ err ε) :
    Tendsto (f 0) T.regime (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  apply T.regime_iff.mpr
  intro δ hd
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hr))] with ε he W hw
  filter_upwards [(h ε W hw).eventually (gt_mem_nhds (by positivity : 0 < (r/2)^2*δ))] with b hb
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (r/2))
  refine lt_of_le_of_lt (sq_markov _ _ (half_pos hr) ?_) hb
  intro Q hQ
  rw [Real.dist_eq,sub_zero,not_lt] at hQ
  linarith only [hQ,he,abs_sub_abs_le_abs_sub (f 0 Q) (f ε Q),hf ε Q]

structure FixedLimit {A : Type*} (l : Filter A) (Q : A → T.Array) : Prop where
  bary : ∀ u i, Tendsto (fun x => (T.bary (Q x) u).atom i) l (𝓝 ((T.P.refLaw u.2).atom i))
  left : ∀ k ψ, Tendsto (fun x => T.gap 0 k ψ (Q x)) l (𝓝 0)
  right : ∀ k ψ, Tendsto (fun x => T.flip.gap 0 k ψ (T.reverseArray (Q x))) l (𝓝 0)

set_option maxHeartbeats 1500000 in
theorem fixed : T.FixedLimit T.regime id where
  bary u i := T.regime_estimate (f := fun Q => (T.bary Q u).atom i)
    (a := (T.P.refLaw u.2).atom i) (fun _ hr => Eventually.of_forall fun _ _ hw =>
      (hw.barycentre hr).mono fun _ hb Q hQ => hb Q hQ u i)
  left k ψ := T.regime_square (fun ε => T.gap ε k ψ) (fun _ _ h => h.gap_sq k ψ)
    (T.need_zero k) (fun ε Q => T.gap_diff ε k ψ Q)
  right k ψ := T.regime_square (fun ε Q => T.flip.gap ε k ψ (T.reverseArray Q))
    (fun _ _ h => h.reverse_sq k ψ) (T.flip.need_zero k)
    (fun ε Q => T.flip.gap_diff ε k ψ (T.reverseArray Q))

/-- It suffices to bound the score at limits of approximately fixed arrays. -/
def FixedBound (D : ℝ) :=
  ∀ (l : Filter T.Array), NeBot l → T.FixedLimit l id →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ Q in l, T.delta Q ≤ D + δ

theorem cost_of_planting {D : ℝ} (h : T.FixedBound D) : T.Cheap D :=
  (T.likely_bound (h T.regime inferInstance T.fixed)).cheap


end Template
end ThreeSat.Model
