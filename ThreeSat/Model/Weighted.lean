module
public import ThreeSat.Model.OpenTest
import all ThreeSat.Model.OpenTest
public import ThreeSat.Model.Proportions
import all ThreeSat.Model.Proportions
@[expose] public section


/-! Drop the size biases of a pool and of a public class. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


theorem weighted_limit {A : Type} (P : ℕ → Law A) {f g : ℕ → A → ℝ}
    {S : ℕ → ℝ} {a C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x, 0 < (P n).atom x → |f n x / S n - a| ≤ δ)
    (hg : ∀ n x, |g n x| ≤ C) :
    Tendsto (fun n => (P n).E (fun x => f n x * g n x) / S n - a*(P n).E (g n))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let δ := ε / (C+1)
  have hc : 0 < C+1 := by positivity
  have hd : 0 < δ := div_pos he hc
  have hl : δ*C < ε := by
    have H := mul_lt_mul_of_pos_left (lt_add_one C) hd
    rwa [show δ*(C+1) = ε from div_mul_cancel₀ _ hc.ne'] at H
  filter_upwards [hf δ hd] with n hn
  rw [Real.dist_eq,sub_zero,← Law.E_div,← Law.E_scale,← Law.E_sub]
  refine lt_of_le_of_lt ((Law.E_abs _ _).trans (Law.E_le _ ?_)) hl
  intro x hx
  rw [← div_mul_eq_mul_div,← sub_mul,abs_mul]
  exact mul_le_mul (hn x hx) (hg _ _) (abs_nonneg _) hd.le

namespace Template
variable {T : Template} {W : Window T.C} {ε : ℝ} {F : T.Array → ℝ}
  {a : T.L.A} {u : T.Kind}

theorem regular_eval (hF : T.Smooth F) (ψ : T.Test) (Q : T.Array) (u : T.Kind) :
    |F Q * (Q u).E ψ.eval| ≤ hF.choose := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((Law.E_abs _ _).trans (Law.E_le _ fun _ _ => ψ.bound _))).trans (hF.choose_spec.bound _)

namespace Runs
variable (h : T.Runs W ε)
include h

theorem weight_pool (k : T.P.K) {g : ℕ → T.Record → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ b z, |g b z| ≤ C) :
    Tendsto (fun b => (T.sample W b).E (fun z =>
      ((T.leftPool k (T.showAll z)).card:ℝ) * g b z) / W.N b -
      ε*T.P.mass k * (T.sample W b).E (g b)) atTop (𝓝 0) := by
  refine weighted_limit (T.sample W) hc ?_ hg
  intro δ hd
  have hh := Metric.tendsto_nhds.mp (h.scales.publicOpen k).lim δ hd
  filter_upwards [eventually_across.mp hh,h.ordinary,W.cut_pos] with b hb ho hc' z hz
  rw [left_count (ho z hz).2.2]
  simpa only [Real.dist_eq] using! (hb _ (hc' _ (sample_cases hz).1)).le

theorem weight_class (a : T.L.A) {g : ℕ → T.Record → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ b z, |g b z| ≤ C) :
    Tendsto (fun b => (T.sample W b).E (fun z => (T.count a z.1:ℝ) * g b z) / W.N b -
      T.L.mass a * (T.sample W b).E (g b)) atTop (𝓝 0) := by
  refine weighted_limit (T.sample W) hc ?_ hg
  intro δ hd
  have hh := Metric.tendsto_nhds.mp (h.scales.classes a).lim δ hd
  filter_upwards [eventually_across.mp hh,W.cut_pos] with b hb hc' z hz
  simpa only [Real.dist_eq] using! (hb _ (hc' _ (sample_cases hz).1)).le

set_option maxHeartbeats 650000 in
theorem report_limit (a : T.L.A) (i : ℕ) (hF : T.Smooth F) (ψ : T.Test) :
    Tendsto (fun b => (T.sample W b).E (fun z =>
      (T.count a z.1:ℝ) * T.reports W b a i F ψ z) / W.N b -
      T.L.mass a * (T.randomArray W b).E
        (fun Q => F Q * T.partialUpdate ε a i ψ Q)) atTop (𝓝 0) := by
  have H := h.weight_class (C := hF.choose) (g := fun b => T.reports W b a i F ψ) a hF.choose_spec.nn
    (fun b z => report_le (hF.choose_spec.bound (T.empirical W b (T.showAll z)))
      (ψ.bound (T.actualAt W b a i z)) (i ∉ (T.partOf a z).val))
  simpa only [mul_sub,mul_zero,sub_add_sub_cancel,zero_add] using
    H.add ((h.open_test a i hF ψ).const_mul (T.L.mass a))

end Runs

end Template
end ThreeSat.Model
