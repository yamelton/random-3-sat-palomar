module
public import ThreeSat.Cut.Renew
import all ThreeSat.Cut.Renew
@[expose] public section


/-! Reversing the path from the replaced subtree. At the endpoint
the path sum is integrated against the original edge law. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

abbrev Probe := Tag → Hist → ℝ

def beyond (b : Bool) (i : Tag) := atSide (!b) i.1

def propagate (n : ℕ) (z : Point) (j : ℕ) (y : Hist) :=
  branch n ((focus z).turn j) (Function.update z.1.1.2 z.2 y)

theorem beyond_center (b : Bool) (n : ℕ) (z : Point) :
    beyond b (center n b z) = z.1.1.2 z.2 := outside _ _ _

theorem beyond_child (b : Bool) (n : ℕ) (x : Label) (j : ℕ) :
    beyond (!b) (tag n b x j) = branch n ⟨x.1.1,j⟩ x.1.2 := by
  simp only [beyond,tag,key,Bool.not_not,inside]

namespace Plant
variable (G : Plant)

def spread (b : Bool) (d : ℕ) (f : Probe) :=
  G.tags.E (fun i => G.renew (!b) G.depth d (beyond b i) (f i))

def rise (b : Bool) (f : Probe) : Probe :=
  fun i y => (G.move b i).E fun z =>
    ∑ j ∈ (focus z).rest, f (tag G.depth b z.1 j) (propagate G.depth z j y)

theorem spread_mono {b : Bool} {d : ℕ} {f g : Probe}
    (h : ∀ i, 0 < G.tags.atom i → ∀ y, f i y ≤ g i y) :
    G.spread b d f ≤ G.spread b d g :=
  G.tags.E_mono_pos fun i hi => G.renew_mono (h i hi)

theorem spread_add (b : Bool) (d : ℕ) (f g : Probe) :
    G.spread b d (fun i y => f i y + g i y) = G.spread b d f + G.spread b d g := by
  simp only [spread,Frame.renew_add,Law.E_add]

theorem spread_scale (b : Bool) (d : ℕ) (r : ℝ) (f : Probe) :
    G.spread b d (fun i y => r*f i y) = r*G.spread b d f := by
  simp only [spread,Frame.renew_scale,Law.E_scale]

theorem spread_end (b : Bool) (f : Probe) (h : ∀ i, f i (beyond b i) = 0) :
    G.spread b G.depth f = 0 := by
  rw [spread,← G.tags.E_const 0]
  refine G.tags.E_congr_pos fun i hi => ?_
  have hi' := (Law.joint_pos _ _ _).mp hi
  have hh := (Law.prod_pos _ _ _).mp hi'.1
  have he : Hist.cut G.depth (beyond b i) = beyond b i := by
    cases b
    · exact G.valid_hist hh.1
    · exact G.valid_hist hh.2
  rw [← he]
  exact G.renew_end _ _ _ _ (by rw [he,h])

theorem spread_rise {d : ℕ} (hd : d < G.depth) (b : Bool) (f : Probe) :
    G.spread b d (G.rise b f) = G.spread (!b) (d+1) f := by
  let g (z : Point) (j : ℕ) := G.renew (!b) G.depth d (z.1.1.2 z.2)
    (fun y => f (tag G.depth b z.1 j) (propagate G.depth z j y))
  have hs : G.spread b d (G.rise b f) =
      (G.visit b).E (fun z => ∑ j ∈ (focus z).rest, g z j) := by
    unfold spread rise
    simp_rw [Frame.renew_E]
    rw [G.move_E b]
    simp only [beyond_center,Frame.renew_sum,g]
  rw [hs,G.reverse_visit b g]
  unfold spread
  rw [← G.visit_map b,Law.E_map]
  apply Law.E_congr
  intro z
  change _ = G.renew (!(!b)) G.depth (d+1) (beyond (!b) (tag G.depth b z.1 z.2)) _
  rw [beyond_child,Bool.not_not,G.renew_branch _ hd]
  rfl

end Plant

end ThreeSat.Network

