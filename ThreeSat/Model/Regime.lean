module
public import ThreeSat.Model.UniformDelta
import all ThreeSat.Model.UniformDelta
@[expose] public section


/-! The two successive limits in probability form a filter on the
space of finite posterior arrays. This permits testing the fixed point
identities separately without selecting a random subsequence. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def likely (s : Set T.Array) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ W : Window T.C, T.Runs W ε → ∀ᶠ b in atTop,
      (T.randomArray W b).mass (fun Q => Q ∉ s) < δ

def regime : Filter T.Array where
  sets := {s | T.likely s}
  univ_sets := by
    intro δ hd
    exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ => by
      simpa [Law.mass] using hd
  sets_of_superset := by
    intro s t hs hst δ hd
    filter_upwards [hs δ hd] with ε he W hw
    filter_upwards [he _ hw] with b hb
    exact lt_of_le_of_lt (Law.mass_mono _ fun _ hn hx => hn (hst hx)) hb
  inter_sets := by
    intro s t hs ht δ hd
    filter_upwards [hs _ (half_pos hd),ht _ (half_pos hd)] with ε he he' W hw
    filter_upwards [he _ hw,he' _ hw] with b hb hb'
    have hh := add_lt_add hb hb'
    rw [add_halves,Law.mass,Law.mass,← Law.E_add] at hh
    refine lt_of_le_of_lt (Law.E_mono _ ?_) hh
    intro Q
    by_cases h : Q ∈ s <;> by_cases h' : Q ∈ t <;> simp [h,h']

instance regime_ne : NeBot T.regime := by
  apply Filter.neBot_iff.mpr
  intro h
  have he : T.likely ∅ := by
    change (∅ : Set T.Array) ∈ T.regime
    rw [h]; exact mem_bot
  have hr : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨ε,hε,hw⟩ := (hr.and (he _ zero_lt_one)).exists
  obtain ⟨b,hb⟩ := (hw (T.terminal ε hε) (T.terminal_runs hε)).exists
  simp [Law.mass] at hb

theorem regime_iff {p : T.Array → Prop} :
    (∀ᶠ Q in T.regime, p Q) ↔
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0:ℝ),
        ∀ W : Window T.C, T.Runs W ε → ∀ᶠ b in atTop,
         (T.randomArray W b).mass (fun Q => ¬p Q) < δ := Iff.rfl

theorem likely_bound {D : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ Q in T.regime, T.delta Q ≤ D + δ) :
    T.MeanBound D := by
  intro δ hd
  let C := |T.deltaBound| + |D+δ/2| + 1
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [T.regime_iff.mp (h _ (half_pos hd)) _ (div_pos (half_pos hd) hc)] with ε he W hw
  filter_upwards [he W hw] with b hb
  have hm := (lt_div_iff₀' hc).mp hb
  have hn := (T.randomArray W b).E_mono (g := fun Q =>
    D+δ/2 + C * ind (¬T.delta Q ≤ D+δ/2)) (f := T.delta) (by
      intro Q
      dsimp only
      by_cases hh : T.delta Q ≤ D+δ/2
      · simp [hh]
      rw [ind_true hh,mul_one]
      unfold C
      linarith only [(le_abs_self _).trans (T.delta_bound Q),le_abs_self T.deltaBound,
        neg_le_abs (D+δ/2)])
  rw [Law.E_add,Law.E_const,Law.E_scale] at hn
  unfold Law.mass at hm
  unfold expected
  linarith only [hm,hn]

theorem regime_estimate {f : T.Array → ℝ} {a : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ W : Window T.C, T.Runs W ε → ∀ᶠ b in atTop, ∀ Q,
        0 < (T.randomArray W b).atom Q → |f Q - a| ≤ r) :
    Tendsto f T.regime (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  apply T.regime_iff.mpr
  intro δ hd
  filter_upwards [h _ (half_pos hr)] with ε he W hw
  filter_upwards [he W hw] with b hb
  apply lt_of_le_of_lt _ hd
  apply Law.E_le
  intro Q hQ
  rw [ind_false (by rw [not_not,Real.dist_eq]; exact (hb Q hQ).trans_lt (half_lt_self hr))]


end Template
end ThreeSat.Model
