module
public import ThreeSat.Model.Edge
import all ThreeSat.Model.Edge
public import ThreeSat.Law.Pinned
import all ThreeSat.Law.Pinned
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


variable {P : Law T.Profile} {G : T.Profile → Prop} {I : T.Indices} {k : T.P.K}

set_option maxHeartbeats 800000 in
theorem edge_correct (h : 0 < (T.edge P G I k).b) : (T.edge P G I k).Correct := by
  refine ⟨trim_nn _ _ _,h,?_⟩
  intro x hx i
  have hs : T.slack x := (T.trim_pos hx.2).2.1
  let t := dec (T.e i) x
  have H := (T.edge_slice hs i).pinned I t
  refine Law.Slice.event (H.change (g := T.edgeDrop x) ?_) ?_
  · intro y _ he
    change T.which y.2 = i.val at he
    simp only [edgeDrop,t,he]
    rfl
  · intro y hy
    have hh := (Law.prod_pos _ _ y).mp hy
    exact (refineAs_eq (p := fun v => T.P.f v = k) (x := T.which y.2) (T.known hs hh.2) i).symm

theorem edge_weight (x : T.Profile) (hx : G x) (hs : T.slack x) (i : T.P.Colour k) :
    (T.edge P G I k).k i x = T.m x i := by
  have h : 0 < (T.edgeCount k x:ℝ) := by exact_mod_cast T.edgeCount_pos hs k
  change T.trim G (T.edgeCount k) x * T.edgeBias k i x = _
  rw [trim,if_pos ⟨hx,hs⟩,edgeBias,mul_div_cancel₀ _ h.ne']

theorem edge_zero (x : T.Profile) (hx : ¬G x) (i : T.P.Colour k) :
    (T.edge P G I k).k i x = 0 := by
  change T.trim G (T.edgeCount k) x * _ = _
  rw [trim,if_neg (mt And.left hx),zero_mul]

def drawEdge (W : Window T.C) (I : ℕ → T.Indices) (k : T.P.K) (b : ℕ) :=
  T.edge (W.weights b) (W.keep b) (I b) k

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem edge_correct (I : ℕ → T.Indices) (k : T.P.K) :
    ∀ᶠ b in atTop, (T.drawEdge W I k b).Correct := by
  filter_upwards [h.trim_active (f := T.edgeCount k) (h.scales.publicEdges k)
    (mul_pos (sub_pos.mpr h.range.2) (T.P.pos k))] with b hb
  exact T.edge_correct hb

theorem edge_close (I : ℕ → T.Indices) (k : T.P.K) (i : T.P.Colour k) :
    W.close (fun b => (T.drawEdge W I k b).k i)
      ((1-ε)*T.P.mass k * (T.P.prior k).atom i) := by
  rw [T.P.weight,mul_assoc,mul_div_cancel₀ _ (T.P.pos k).ne']
  refine ⟨(h.scales.edges i).cong ?_,Eventually.of_forall fun _ x hx => T.edge_zero x hx i⟩
  filter_upwards [W.mem,h.scales.slack] with z hz hs
  rw [drawEdge,T.edge_weight _ hz hs]
  rfl

theorem edge_bias (I : ℕ → T.Indices) (k : T.P.K) :
    W.Bias (fun b => (T.drawEdge W I k b).B) (fun b => (T.drawEdge W I k b).k)
      (fun b => (T.drawEdge W I k b).b) (T.P.prior k) ((1-ε)*T.P.mass k) :=
  ⟨mul_pos (sub_pos.mpr h.range.2) (T.P.pos k),
    (h.edge_correct I k).mono fun _ hb => hb.represents,h.edge_close I k⟩

theorem edge_spill (I : ℕ → T.Indices) (k : T.P.K) :
    Tendsto (fun b => (T.drawEdge W I k b).spill (T.view (I b))) atTop (𝓝 0) :=
  Window.sample_mi (W := W) (S := T.drawEdge W I k) (h.edge_correct I k)
    (fun _ => rfl) (mul_pos (sub_pos.mpr h.range.2) (T.P.pos k)) (h.edge_close I k)
    (d := fun i => unitCount (T.e i)) (fun _ => rfl) (fun b => T.view (I b))

end Runs

end Template
end ThreeSat.Model
