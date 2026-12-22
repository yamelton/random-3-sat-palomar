module
public import ThreeSat.Model.Error
import all ThreeSat.Model.Error
@[expose] public section


/-!
Cost of planting reduced to the charge of the posterior partner laws.
The result chooses deterministic feasible profiles. It has no premise
about differentiability or convergence of posterior arrays.
-/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def Cheap (D : ℝ) :=
  ∃ (b : ℕ → ℕ) (x : ℕ → T.Profile),
    Tendsto b atTop atTop ∧ (∀ n, T.slack (x n)) ∧
    Scaled atTop (fun n => (b n:ℝ)) x (T.goal 0) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, T.loss (x n) / b n ≤ D + δ

def SmallPins (I : ℕ → T.Indices) :=
  Tendsto (fun b => T.budget (I b) / (b:ℝ)^8) atTop (𝓝 0)

/-- Only charges in the interior of a scale interval need to be tested. -/
def ChargeBound (I : ℕ → T.Indices) (D : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ W : Window T.C, T.Runs W ε → ∀ᶠ b in atTop, T.charges W I b ≤ D + δ

variable {T} {I : ℕ → T.Indices} {D : ℝ}

theorem SmallPins.bounded (hp : T.SmallPins I) :
    Window.bounded (fun b => T.H (I b) b) := by
  apply T.bounded zero_le_one
  filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with b hb hn
  exact ((div_lt_iff₀ (by positivity)).mp hb).le

theorem goal_cont (T : Template) (c : T.C) :
    Continuous (fun ε => T.goal ε c) := by
  rcases T.coord_cases c with (⟨u,rfl⟩|⟨v,rfl⟩|⟨i,rfl⟩) <;> simp only [goal_l,goal_r,goal_e] <;> fun_prop

theorem ChargeBound.approx (H : T.ChargeBound I D) (hp : T.SmallPins I)
    {δ : ℝ} (hd : 0 < δ) (B : ℕ) :
    ∃ (b : ℕ) (x : T.Profile), B ≤ b ∧ T.slack x ∧
      (∀ i, |(x i:ℝ)/b - T.goal 0 i| < δ) ∧ T.loss x / b ≤ D + δ := by
  let d := δ/8
  have hd' : 0 < d := by unfold d; positivity
  have h₀ : Tendsto (fun a => a*T.income + (1-a)*(D+3*d)) (𝓝 (0:ℝ)) (𝓝 (D+3*d)) := by
    have hc : Continuous (fun a => a*T.income + (1-a)*(D+3*d)) := by fun_prop
    simpa using hc.tendsto 0
  have ha : ∀ᶠ a in 𝓝[>] (0:ℝ), a*T.income + (1-a)*(D+3*d) < D+4*d :=
    (h₀.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  have h01 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a,ha',ha''⟩ := (h01.and ha).exists
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), T.penalty ε < d :=
    (T.penalty_zero.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hd')
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, |T.goal ε i - T.goal 0 i| < δ/2 := by
    rw [eventually_all]
    intro i
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      ((T.goal_cont i).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto _ (half_pos hd)
  obtain ⟨ε,he',hh,ht',hc⟩ :=
    (h01.and (he.and (ht.and (H d hd')))).exists
  obtain ⟨W,x,hW,_,hx,heq⟩ := T.selection he' ha' I
  have hU : ∀ᶠ b in atTop, ∀ i, |(x b i:ℝ)/(b:ℝ)^8 - T.goal ε i| < δ/2 := by
    rw [eventually_all]
    intro i
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hx.fast i).lim _ (half_pos hd)
  have hy : ∀ᶠ b in atTop, D + 5*d < (1-(T.terminal ε he').bad b)*(D+δ) := by
    have hm := (((T.terminal ε he').rare.lim).const_sub 1).mul_const (D+δ)
    rw [sub_zero,one_mul] at hm
    exact hm.eventually (lt_mem_nhds (by unfold d; linarith))
  obtain ⟨b,hb,hsl,hb',hs,hD,hg,hc',h'⟩ :=
    (((tendsto_pow_atTop (by decide : 8 ≠ 0)).eventually (eventually_ge_atTop B)).and
      (hx.slack.and (hU.and (heq.and ((hW.increment I hp.bounded hd').and
      ((hp.eventually (gt_mem_nhds hd')).and ((hc W hW).and hy))))))).exists
  refine ⟨b^8,x b,hb,hsl,fun i => ?_,?_⟩
  · rw [Nat.cast_pow,← sub_add_sub_cancel _ (T.goal ε i) _]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith only [hb' i,ht' i])
  · rw [Nat.cast_pow]
    have hv := mul_le_mul_of_nonneg_left (show T.derivative W I b ≤ D+3*d by linarith)
      (sub_nonneg.mpr ha'.2.le)
    have hw : 0 ≤ 1 - (T.terminal ε he').bad b := sub_nonneg.mpr (Law.mass_le _ _)
    by_contra! h
    linarith only [hs,h',hv,hg,ha'',mul_le_mul_of_nonneg_left h.le hw]

theorem ChargeBound.cheap (H : T.ChargeBound I D) (hp : T.SmallPins I) : T.Cheap D := by
  let d := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) clock_top).const_div_atTop 1
  choose b x hb hs hi hc using fun n => H.approx hp (δ := d n) (by unfold d; positivity) n
  refine ⟨b,x,tendsto_atTop_mono hb tendsto_id,hs,?_,?_⟩
  · intro i
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' _ hd
    exact Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact (hi n i).le
  · intro δ hδ
    filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn
    exact (hc n).trans (add_le_add_right hn.le _)


end Template
end ThreeSat.Model
