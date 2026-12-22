module
public import ThreeSat.Model.Observe
import all ThreeSat.Model.Observe
@[expose] public section


/-! The limiting update identity against arbitrary bounded old-graph
tests and a Lipschitz test of the distinguished posterior. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity
namespace Template

variable {T : Template}

structure Test (T : Template) where
  eval : T.Msg → ℝ
  lip : ℝ
  nn : 0 ≤ lip
  bound : ∀ q, |eval q| ≤ 1
  diff : ∀ q p, |eval q - eval p| ≤ lip * q.tv p

namespace Insertion
variable {J Y I : Type} [Fintype J] [Fintype Y] (D : T.Insertion J Y I)
    {W : Window T.C} {ε : ℝ} {b : ℕ} {δ : ℝ}

omit [Fintype J] [Fintype Y] in
theorem integrate_ratio {P U : Law I} (h : P.AC U) (v : I → ℝ) :
    P.E v = U.E (fun i => ratio P U i * v i) := by
  have hs : P.support ⊆ U.support := by simpa [Finset.subset_iff] using! h
  rw [P.E_eq_on _ hs,U.E_eq]
  exact sum_congr rfl fun i hi => by
    rw [ratio,← mul_assoc,mul_div_cancel₀ _ ((U.mem i).mp hi).ne']

variable {D}
theorem Good.target (h : D.Good W b δ) (f : Y → T.P.I) (ψ : T.Test) (g : T.Public)
    (hg : 0 < (T.seen W b).atom g) :
    |(D.actual W b g).E (fun i => ψ.eval (D.target W b f (g,i))) -
      D.update (T.empirical W b g) f ψ.eval| ≤
      δ + 2*D.bound*D.gap W b g + 2*D.bound*δ := by
  let F (q : J → T.Msg) := D.Z q * ψ.eval ((D.predict q).map f)
  have hn := zero_le_one.trans D.toRequest.one_le
  have he (q : J → T.Msg) : |F q| ≤ D.bound := by
    unfold F
    rw [abs_mul,abs_of_nonneg (D.toRequest.Z_nn _)]
    exact (mul_le_of_le_one_right (D.toRequest.Z_nn _) (ψ.bound _)).trans
      (D.toRequest.Z_range _).2
  have hP := h.partners g hg
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (h.sample_error g hg hn F he))
  rw [actual,integrate_ratio hP.cap.ac,← Law.E_sub]
  apply le_trans (Law.E_abs _ _)
  have hh := (D.uniform g).E_mono_pos (fun i hi =>
    hP.product_density hn (D.compare W b g) i hi)
  rw [Law.E_add,Law.E_const,Law.E_scale] at hh
  refine le_trans (Law.E_mono _ ?_) hh
  intro i
  have ho : (D.compare W b g i).E D.check = D.Z (D.msgs W b g i) :=
    D.toRequest.independent _
  simp only [F,Insertion.target]
  rw [ho,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ψ.bound _)

theorem AccurateLimit.update (h : D.AccurateLimit) (hw : T.Runs W ε) (f : Y → T.P.I)
    (ψ : T.Test) :
    Tendsto (fun b => (T.seen W b).E fun g =>
      |(D.actual W b g).E (fun i => ψ.eval (D.forecast W b f (g,i))) -
        D.update (T.empirical W b g) f ψ.eval|) atTop (𝓝 0) := by
  obtain ⟨r,hr,hg⟩ := h.rate hw
  have H := ((h.predict hw f).const_mul ψ.lip).add
    ((Good.error hw hr hg).add (hr.const_mul (2*D.bound)))
  simp only [mul_zero,add_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [hg] with b hb
  rw [Real.norm_eq_abs,abs_of_nonneg (Law.E_nonneg _ fun _ => abs_nonneg _)]
  have he := (T.seen W b).E_mono_pos fun g hy => hb.target f ψ g hy
  rw [Law.E_add,Law.E_add,Law.E_const,Law.E_scale,Law.E_const] at he
  rw [joint,Law.E_joint,← Law.E_scale]
  apply le_trans _ (add_le_add_right he _)
  rw [← Law.E_add]
  apply Law.E_mono
  intro g
  apply le_trans (abs_sub_le _ _ _)
  apply add_le_add_left
  rw [← Law.E_sub,← Law.E_scale]
  exact (Law.E_abs _ _).trans (Law.E_mono _ fun _ => ψ.diff _ _)

theorem AccurateLimit.test (h : D.AccurateLimit) (hw : T.Runs W ε) (f : Y → T.P.I)
    (ψ : T.Test) {C : ℝ} (F : T.Array → ℝ) (hF : ∀ Q, |F Q| ≤ C) :
    Tendsto (fun b =>
      (D.joint W b).E (fun p => F (T.empirical W b p.1) * ψ.eval (D.forecast W b f p)) -
      (T.seen W b).E (fun g =>
        F (T.empirical W b g) * D.update (T.empirical W b g) f ψ.eval)) atTop (𝓝 0) := by
  have H := (h.update hw f ψ).const_mul C
  rw [mul_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards with n
  rw [Real.norm_eq_abs,joint,Law.E_joint,← Law.E_sub,← Law.E_scale]
  refine (Law.E_abs _ _).trans <| Law.E_mono _ fun g => ?_
  simp only [Law.E_scale]
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (hF _) (abs_nonneg _)

end Insertion

end Template
end ThreeSat.Model
