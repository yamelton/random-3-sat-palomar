module
public import ThreeSat.Model.Couple
import all ThreeSat.Model.Couple
@[expose] public section


/-! Test the law of the exposed reading against a bounded statistic. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


theorem finite_mean_limit {I : Type} [Fintype I] (P : Law I) {u v : ℕ → I → ℝ}
    (h : ∀ i, Tendsto (fun b => u b i - v b i) atTop (𝓝 0)) :
    Tendsto (fun b => P.E (u b) - P.E (v b)) atTop (𝓝 0) := by
  have H := tendsto_finset_sum univ fun i _ => (h i).const_mul (P.atom i)
  simp only [mul_zero,sum_const_zero,mul_sub,sum_sub_distrib] at H
  exact H.congr fun b => by rw [P.E_full,P.E_full (v b)]

theorem change_bounded {A : Type} {P Q : ℕ → Law A} {C : ℝ} (hc : 0 ≤ C)
    (h : Tendsto (fun b => (P b).tv (Q b)) atTop (𝓝 0)) (f : ℕ → A → ℝ)
    (hf : ∀ b x, |f b x| ≤ C) :
    Tendsto (fun b => (P b).E (f b) - (Q b).E (f b)) atTop (𝓝 0) := by
  have H := h.const_mul (2*C)
  rw [mul_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards with b
  rw [Real.norm_eq_abs]
  exact Law.bounded_diff _ _ hc _ (hf b)

namespace Template
variable (T : Template)

def includeMask {a : T.L.A} (j : T.L.Pattern a) (q : T.Public × T.Graph) :
    T.Reading a := ((q.1,j),q.2)

def remoteShift (W : Window T.C) (b : ℕ) (a : T.L.A) (u : T.Kind) (r : T.Reading a) :=
  (T.query u r.1.1).E fun s => (T.remoteAt W b a s r).tv (T.message W b r.1.1 s)

theorem remote_range (W : Window T.C) (b : ℕ) (a : T.L.A) (u : T.Kind) (r : T.Reading a) :
    T.remoteShift W b a u r ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Law.E_nonneg _ (fun _ => (Law.tv_range _ _).1),Law.E_le _ fun _ _ => (Law.tv_range _ _).2⟩

theorem ideal_mean (W : Window T.C) (b : ℕ) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (a : T.L.A) (f : T.Reading a → ℝ) :
    (T.starDraw W b he a).E (fun w => f (T.starView a w)) =
      (T.L.masks he a).E (fun j => ((T.starRequest j).joint W b).E (fun p => f (T.includeMask j p))) := by
  rw [T.star_by_pattern,Law.E_bind]
  apply Law.E_congr
  intro j
  rw [Insertion.joint,← (T.starRequest j).exposed,Law.E_map,Law.E_map]
  rfl

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

set_option maxHeartbeats 650000 in
theorem observe {a : T.L.A} (f : ℕ → T.Reading a → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ b p, |f b p| ≤ C) :
    Tendsto (fun b => (T.sample W b).E (fun z => f b (T.readings a z)) -
      (T.L.masks h.range a).E (fun j => ((T.starRequest j).joint W b).E
        (fun p => f b (T.includeMask j p)))) atTop (𝓝 0) := by
  have H := change_bounded (P := fun b => T.removedLaw W b a)
    (Q := fun b => T.starDraw W b h.range a) hc (h.removed a)
    (fun b w => f b (T.starView a w)) (fun b w => hf b (T.starView a w))
  simp_rw [T.ideal_mean] at H
  exact H

set_option maxHeartbeats 650000 in
theorem remote_shift (a : T.L.A) (u : T.Kind) :
    Tendsto (fun b => (T.sample W b).E
      (fun z => T.remoteShift W b a u (T.readings a z))) atTop (𝓝 0) := by
  have H := h.observe (a := a) (fun b => T.remoteShift W b a u) zero_le_one fun b r =>
    (abs_of_nonneg (T.remote_range W b a u r).1).le.trans (T.remote_range W b a u r).2
  have he : Tendsto (fun b => (T.L.masks h.range a).E (fun j =>
      ((T.starRequest j).joint W b).E (fun p => T.remoteShift W b a u (T.includeMask j p))))
      atTop (𝓝 0) := by
    have H' := tendsto_finset_sum univ fun j (_ : j ∈ (univ : Finset (T.L.Pattern a))) =>
      (Insertion.AccurateLimit.stable (D := T.starRequest j) (star_limit j) h u).const_mul
        ((T.L.masks h.range a).atom j)
    simp only [mul_zero,sum_const_zero] at H'
    refine H'.congr fun b => ?_
    rw [Law.E_full]
    rfl
  simpa only [sub_add_cancel,zero_add] using H.add he

end Runs

end Template
end ThreeSat.Model
