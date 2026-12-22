module
public import ThreeSat.Model.Vertex
import all ThreeSat.Model.Vertex
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def publicPools (x : T.Profile) := collect T.P.f (T.L.S.pools (T.n x))
def publicSize (x : T.Profile) := collect T.P.f (T.m x)
def likelihood {a : T.L.A} (j : T.L.Pattern a) (x : T.Profile) :=
  chance (T.publicPools x) (T.publicSize x) (hist (T.L.publicTag a) (T.L.all a))
    (T.L.publicPart j)

namespace Scales
variable {T} {ε : ℝ} {α : Type*} {l : Filter α} {A S : α → ℝ} {s : α → T.Profile}
    (h : T.Scales ε l A S s) {a : T.L.A}
include h

theorem colours (w : T.L.Row a) :
    Near l A (fun z => T.starChance w (s z)) (T.L.mask ε w.2) := by
  have H := h.pools.chance h.edges h.size h.range (fun i => (T.P.active i).1)
    (a' := T.L.S.tag w.1) (T.L.allowed w.2)
  simpa only [starChance,Face.removed,Face.mask,T.L.row] using H

theorem published (j : T.L.Pattern a) :
    Near l A (fun z => T.likelihood j (s z)) (T.L.mask ε j) := by
  have H : Fast l A S (fun z => T.publicPools (s z)) T.P.mass := fast_collect h.pools T.P.f
  exact H.chance h.publicEdges h.size h.range T.P.pos (a' := T.L.publicTag a) (T.L.allowed j)

theorem log_likelihood (j : T.L.Pattern a) :
    Tendsto (fun z => log (T.likelihood j (s z))) l (𝓝 (log (T.L.mask ε j))) :=
  (h.published j).lim.log (T.L.mask_pos h.range j).ne'

end Scales

end Template
end ThreeSat.Model
