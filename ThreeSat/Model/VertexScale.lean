module
public import ThreeSat.Model.VertexLaw
import all ThreeSat.Model.VertexLaw
public import ThreeSat.Model.Mask
import all ThreeSat.Model.Mask
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem vertex_correct (I : ℕ → T.Indices) (a : T.L.A) :
    ∀ᶠ b in atTop, (T.drawVertex W I a b).Correct := by
  filter_upwards [h.trim_active (f := T.count a) (h.scales.classes a)
    (T.L.pos a)] with b hb
  exact T.vertex_correct hb

theorem vertex_close (I : ℕ → T.Indices) (a : T.L.A) (w : T.L.Row a) :
    W.close (fun b => (T.drawVertex W I a b).k w)
      (T.L.mass a * (T.L.rows h.range a).atom w) := by
  rw [T.L.rows_atom,← mul_assoc,mul_div_cancel₀ _ (T.L.pos a).ne']
  refine ⟨((h.scales.left w.1).mul (h.scales.colours w)).cong ?_,
    Eventually.of_forall fun _ x hx => T.vertex_zero x hx w⟩
  filter_upwards [W.mem,h.scales.slack] with z hz hs
  rw [drawVertex,T.vertex_weight _ hz hs,div_mul_eq_mul_div]
  rfl

theorem vertex_bias (I : ℕ → T.Indices) (a : T.L.A) :
    W.Bias (fun b => (T.drawVertex W I a b).B) (fun b => (T.drawVertex W I a b).k)
      (fun b => (T.drawVertex W I a b).b) (T.L.rows h.range a) (T.L.mass a) :=
  ⟨T.L.pos a,(h.vertex_correct I a).mono fun _ hb => hb.represents,h.vertex_close I a⟩

theorem vertex_spill (I : ℕ → T.Indices) (a : T.L.A) :
    Tendsto (fun b => (T.drawVertex W I a b).spill (T.view (I b))) atTop (𝓝 0) :=
  Window.sample_mi (W := W) (S := T.drawVertex W I a) (h.vertex_correct I a)
    (fun _ => rfl) (T.L.pos a) (h.vertex_close I a)
    (d := T.jump) (fun _ => rfl) (fun b => T.view (I b))

theorem log_part (I : ℕ → T.Indices) (a : T.L.A) (w : T.L.Row a) :
    Tendsto (fun b => (W.weights b).E fun x =>
      (T.drawVertex W I a b).k w x/W.N b * log (T.likelihood w.2 x)) atTop
      (𝓝 (T.L.mass a * (T.L.rows h.range a).atom w * log (T.L.mask ε w.2))) := by
  let c := T.L.mass a * (T.L.rows h.range a).atom w * log (T.L.mask ε w.2)
  have he := ((h.vertex_close I a w).1.lim.mul (h.scales.log_likelihood w.2)).sub_const c
  rw [show _ - c = 0 from sub_self c] at he
  rw [← tendsto_sub_nhds_zero_iff]
  have ht := tendsto_mean_cut (P := W.weights) (l := atTop) (G := W.keep) (r := fun _ => |c|)
    (f := fun b x => (T.drawVertex W I a b).k w x/W.N b * log (T.likelihood w.2 x) - c)
    he (by
      refine Eventually.of_forall fun b x _ hx => ?_
      simp [drawVertex,T.vertex_zero x hx w])
    (W.rare.scale |c|).lim
  simpa only [Law.E_sub,Law.E_const] using ht

end Runs

end Template
end ThreeSat.Model
