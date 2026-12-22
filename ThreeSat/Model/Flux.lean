module
public import ThreeSat.Model.OneOpen
import all ThreeSat.Model.OneOpen
public import ThreeSat.Model.OpenAverage
import all ThreeSat.Model.OpenAverage
public import ThreeSat.Model.Weighted
import all ThreeSat.Model.Weighted
@[expose] public section


/-! At fixed positive opening fraction, the empirical posterior array
satisfies the corresponding masked update in mean square. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


theorem mix_mul (ε : ℝ) {a : T.L.A} {i : ℕ} (hi : i ∈ T.L.all a)
    (ψ : T.Test) (Q : T.Array) : T.partialUpdate ε a i ψ Q = ε*T.mixAt ε a i ψ Q := by
  rw [partialUpdate,mixAt,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,T.L.conditional_mul hi, mul_assoc]

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε) {F : T.Array → ℝ}
include h

theorem end_limit (k : T.P.K) (hF : T.Smooth F) (ψ : T.Test) (a : T.L.A)
    (i : ℕ) (hi : i ∈ T.L.all a) :
    Tendsto (fun b => (T.sample W b).E (fun z =>
      (T.count a z.1:ℝ) * T.endTerm W b k F ψ a i z) / W.N b -
      ε * (T.randomArray W b).E (fun Q =>
        F Q * (T.socketFee a i k * T.mixAt ε a i ψ Q))) atTop (𝓝 0) := by
  have H := (h.report_limit a i hF ψ).const_mul (ind (T.L.publicTag a i = k))
  rw [mul_zero] at H
  refine H.congr fun b => ?_
  rw [mul_sub]
  apply congrArg₂ (· - ·)
  · rw [← mul_div_assoc,← Law.E_scale]
    exact congrArg (· / W.N b) (Law.E_congr _ fun _ => mul_left_comm _ _ _)
  · rw [← Law.E_scale,← Law.E_scale,← Law.E_scale]
    apply Law.E_congr
    intro Q
    rw [T.mix_mul ε hi,socketFee]
    ring

theorem outgoing (k : T.P.K) (hF : T.Smooth F) (ψ : T.Test) :
    Tendsto (fun b => (T.sample W b).E (T.openSum W b k F ψ) / W.N b -
      ε * (T.randomArray W b).E (fun Q => F Q * T.need ε k ψ Q)) atTop (𝓝 0) := by
  have H := tendsto_finset_sum univ fun a _ => tendsto_finset_sum (T.L.all a)
    (h.end_limit k hF ψ a)
  simp only [sum_const_zero] at H
  apply H.congr'
  filter_upwards [h.open_average k F ψ] with b hb
  rw [hb]
  simp only [sum_div,need,mul_sum,Law.E_sum,sum_sub_distrib]

set_option maxHeartbeats 650000 in
theorem incoming (k : T.P.K) (hF : T.Smooth F) (ψ : T.Test) :
    Tendsto (fun b => (T.sample W b).E (T.openSum W b k F ψ) / W.N b -
      ε * (T.randomArray W b).E (fun Q => F Q * (T.P.mass k * (Q (true,k)).E ψ.eval)))
      atTop (𝓝 0) := by
  have H := h.weight_pool k
    (g := fun b z => T.leftTest k F ψ (T.empirical W b (T.showAll z))) hF.choose_spec.nn
    (fun b z => regular_eval hF ψ (T.empirical W b (T.showAll z)) (true,k))
  refine H.congr fun b => ?_
  rw [mul_assoc,← Law.E_scale (T.sample W b) (T.P.mass k)]
  unfold openSum
  rw [randomArray,seen,Law.E_map,Law.E_map]
  apply congrArg₂ (· - ·) rfl
  exact congrArg (ε * ·) (Law.E_congr _ fun _ => mul_left_comm _ _ _)

theorem gap_test (k : T.P.K) (hF : T.Smooth F) (ψ : T.Test) :
    Tendsto (fun b => (T.randomArray W b).E (fun Q => F Q * T.gap ε k ψ Q)) atTop (𝓝 0) := by
  have H := ((h.outgoing k hF ψ).sub (h.incoming k hF ψ)).div_const ε
  rw [sub_zero,zero_div] at H
  refine H.congr fun b => ?_
  rw [sub_sub_sub_cancel_left,← mul_sub,mul_div_cancel_left₀ _ h.range.1.ne',← Law.E_sub]
  exact Law.E_congr _ fun _ => (mul_sub _ _ _).symm

theorem gap_sq (k : T.P.K) (ψ : T.Test) :
    Tendsto (fun b => (T.randomArray W b).E (fun Q => T.gap ε k ψ Q ^ 2)) atTop (𝓝 0) := by
  simpa only [pow_two] using h.gap_test k (T.gap_smooth ε k ψ) ψ

theorem reverse_sq (k : T.P.K) (ψ : T.flip.Test) :
    Tendsto (fun b => (T.randomArray W b).E (fun Q =>
      T.flip.gap ε k ψ (T.reverseArray Q) ^ 2)) atTop (𝓝 0) :=
  (h.flip.gap_sq k ψ).congr' (h.flip_mean (fun Q => T.flip.gap ε k ψ Q ^ 2))

end Runs

end Template
end ThreeSat.Model
