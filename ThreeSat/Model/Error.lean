module
public import ThreeSat.Model.Combine
import all ThreeSat.Model.Combine
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Face
variable {P : Palette} (L : Face P)

def penalty (ε : ℝ) (a : L.A) :=
  -(∑ w : L.Row a, L.d w.1 * (L.mask ε w.2 * log (L.mask ε w.2)))

theorem penalty_eq {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (a : L.A) :
    L.penalty ε a = -(∑ w : L.Row a, L.mass a * (L.rows he a).atom w * log (L.mask ε w.2)) := by
  unfold penalty
  congr 1
  apply sum_congr rfl
  intro w _
  rw [L.rows_atom,← mul_assoc (L.mass a),mul_div_cancel₀ _ (L.pos _).ne',mul_assoc]

theorem penalty_zero (a : L.A) :
    Tendsto (fun ε => L.penalty ε a) (𝓝 0) (𝓝 0) := by
  have H (w : L.Row a) :
      Tendsto (fun ε => L.d w.1 * (L.mask ε w.2 * log (L.mask ε w.2))) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ε => L.mask ε w.2) := by unfold mask; fun_prop
    have hh := ((continuous_mul_log.comp hc).tendsto 0).const_mul (L.d w.1)
    have h₀ : L.mask 0 w.2 = 0 ∨ L.mask 0 w.2 = 1 := by
      unfold mask
      rcases Nat.eq_zero_or_pos ((L.all a).card - w.2.val.card) with h|h
      · simp [h]
      · simp [zero_pow h.ne']
    simp only [Function.comp_apply] at hh
    rcases h₀ with he|he <;> simpa only [he,zero_mul,log_one,mul_zero] using hh
  simpa only [penalty,sum_const_zero,neg_zero] using
    (tendsto_finset_sum univ (fun w _ => H w)).neg

end Face

namespace Template
variable (T : Template)

def penalty (ε : ℝ) := (∑ a, T.L.penalty ε a) + ∑ a, T.R.penalty ε a

theorem penalty_zero : Tendsto T.penalty (𝓝 0) (𝓝 0) := by
  have H := (tendsto_finset_sum univ (fun a _ => T.L.penalty_zero a)).add
    (tendsto_finset_sum univ (fun a _ => T.R.penalty_zero a))
  simpa only [penalty,sum_const_zero,add_zero] using! H

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem mask_limit (I : ℕ → T.Indices) (a : T.L.A) :
    Tendsto (fun b => -((T.drawVertex W I a b).b / W.N b *
      (T.drawVertex W I a b).law.E (T.vertexLog a))) atTop (𝓝 (T.L.penalty ε a)) := by
  rw [T.L.penalty_eq h.range]
  apply Tendsto.neg
  refine (tendsto_finset_sum univ (fun w _ => h.log_part I a w)).congr' ?_
  filter_upwards [h.vertex_correct I a] with b hb
  let D := T.drawVertex W I a b
  let f := fun z : T.Profile × T.L.Row a => log (T.likelihood z.2.2 z.1)
  have he : D.law.E (T.vertexLog a) = D.B.E f := rfl
  rw [show (T.drawVertex W I a b).law.E (T.vertexLog a) = _ from he,
    div_mul_eq_mul_div,hb.represents f,← Law.E_sum,← Law.E_div]
  apply Law.E_congr
  intro x
  simp only [sum_div,div_mul_eq_mul_div,f,drawVertex,vertex]

theorem star_error (I : ℕ → T.Indices) (a : T.L.A) :
    Tendsto (T.starError W I a) atTop (𝓝 (T.L.penalty ε a)) := by
  have H := ((h.vertex_bias I a).size.lim.mul (h.vertex_spill I a)).add (h.mask_limit I a)
  rw [mul_zero,zero_add] at H
  exact H

theorem edge_error (I : ℕ → T.Indices) (k : T.P.K) :
    Tendsto (T.edgeError W I k) atTop (𝓝 0) := by
  have H := (h.edge_bias I k).size.lim.mul (h.edge_spill I k)
  rw [mul_zero] at H
  exact H

theorem residual (I : ℕ → T.Indices) :
    Tendsto (T.residual W I) atTop (𝓝 (T.penalty ε)) := by
  have H := ((tendsto_finset_sum univ (fun a _ => h.star_error I a)).add
    (tendsto_finset_sum univ (fun a _ => h.flip.star_error (T.reversePins ∘ I) a))).sub
    (tendsto_finset_sum univ (fun k _ => h.edge_error I k))
  rw [sum_const_zero,sub_zero] at H
  exact H

theorem increment (I : ℕ → T.Indices) (hb : Window.bounded (fun b => T.H (I b) b))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b in atTop, T.derivative W I b ≤ T.charges W I b + T.penalty ε + δ := by
  have H := (h.linearize I hb).add (h.residual I)
  rw [zero_add] at H
  filter_upwards [H.eventually (gt_mem_nhds (lt_add_of_pos_right (T.penalty ε) hd)),
    h.aggregate_estimate I] with b h₁ h₂
  linarith only [h₁,h₂]

end Runs

end Template
end ThreeSat.Model
