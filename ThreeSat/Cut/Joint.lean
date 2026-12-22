module
public import ThreeSat.Cut.Population
import all ThreeSat.Cut.Population
public import ThreeSat.Law.Marginal
import all ThreeSat.Law.Marginal
@[expose] public section


/-!
Cost of one change of exterior. For the summable bound we compare
joint transitions with state included. For each fixed distance it is
enough to have a good approximation to the conditional transition that
depends only on the interior history and state.
-/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

namespace Plant
variable (G : Plant)


def line (b : Bool) (x y : Hist) :=
  (G.state (orient b x y)).joint (fun s => G.silent b (orient b x y,s))

theorem conditional_line (b : Bool) (x y v : Hist) :
    (G.state (orient b x y)).E (fun s => G.error b (G.silent b) (orient b x y,s) v) ≤
      4 * (G.line b x y).hellinger (G.line b x v) := by
  simp only [line,error,substitute,inside]
  exact Law.posterior_hel _ _ _ _

theorem far (H : Advice) (b : Bool) (d : ℕ) :
    G.term H b d ≤ 4 * (G.history b G.depth).E (fun x =>
      (G.history (!b) G.depth).E fun y => G.renew (!b) G.depth d y
        (fun v => (G.line b x y).hellinger (G.line b x v))) := by
  rw [term_min]
  refine (min_le_right _ _).trans ?_
  rw [charge,spread,G.tags_E b,← Law.E_scale]
  apply Law.E_mono
  intro x
  rw [← Law.E_scale]
  apply Law.E_mono
  intro y
  simp only [beyond,outside]
  rw [← G.renew_E (!b) G.depth d y _ (fun v s =>
    G.error b (G.silent b) (orient b x y,s) v),← G.renew_scale]
  exact G.renew_mono (G.conditional_line b x y)

theorem local_line (H : Advice) (b : Bool) :
    G.localError H b = (G.history b G.depth).E (fun x =>
      (G.history (!b) G.depth).E fun y =>
        (G.line b x y).tv ((G.state (orient b x y)).joint (H b x))) := by
  simp only [localError,G.tags_E b,localGuess,inside,line,Law.tv_joint]

theorem local_le (H : Advice) (b : Bool) (ν : Hist → Hist → Law State) :
    G.localError H b ≤ 2 * (G.history b G.depth).E (fun x =>
      (G.history (!b) G.depth).E fun y =>
        (G.line b x y).tv ((ν x y).joint (H b x))) := by
  rw [localError,G.tags_E b,← Law.E_scale]
  apply Law.E_mono
  intro x
  rw [← Law.E_scale]
  apply Law.E_mono
  intro y
  simp only [localGuess,inside]
  exact Law.tv_posterior _ _ _ _

def root (b : Bool) (z : Point) := atSide b (center G.depth b z).1

theorem line_E (b : Bool) (f : Hist → Hist → State × Point → ℝ) :
    (G.history b G.depth).E (fun x => (G.history (!b) G.depth).E (fun y =>
      (G.line b x y).E (f x y))) =
      (G.visit b).E (fun z =>
        f (G.root b z) (z.1.1.2 z.2) ((center G.depth b z).2,mask z)) := by
  let g (i : Tag) (z : Point) := f (atSide b i.1) (beyond b i) (i.2,mask z)
  have he := G.move_E b g
  rw [G.tags_E b] at he
  simpa only [line,silent,g,Law.E_joint,Law.E_map,inside,beyond_center,
    show ∀ (x y : Hist) (s : State), beyond b (orient b x y,s) = y from fun _ _ _ => outside _ _ _]
    using! he

end Plant

end ThreeSat.Network

