module
public import ThreeSat.Approximation.Insert
import all ThreeSat.Approximation.Insert
@[expose] public section


/-! Exact path operator for the finite signed site. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation


open Stability Path

variable {t : ℝ} (h : 0 < t) (n : ℕ)

def leg (Q : Law Rate) (f : Pair → Bool → ℝ) (z : Mark) (b : Bool) :=
  (Network.iid (Degree.rest z) Q).E fun p => f (background z p) b

theorem average_leg (Q : Law Rate) (f : Pair → Bool → ℝ) :
    (Degree.second h n).E (fun z => leg Q f z (equalSign z)) =
    (markedLaw h n Q).E (fun p => f p true + f p false)/2 := by
  rw [other_sign h n (leg Q f)]
  · simp only [leg,markedLaw,Law.E_add,Law.E_div,Law.E_bind,Law.E_map]
  intro d k i _ hi a b z
  have he : background (Degree.node (d+2) k (Function.update a i b),i) =
      background (Degree.node (d+2) k a,i) :=
    funext (background_same _ _ _ (mem_erase.mp hi).1 _ _)
  unfold leg
  rw [he]
  rfl

theorem site_push (S : Scheme) (hs : S.toFrame = frame h n) (D : Test) (s : Couple) :
    S.push true D s =
    slope t n/2 * (markedLaw h n (S.pool false)).E
      (both (Scheme.duplicate (S.L.kernel true) D) s) := by
  let f (p : Pair) (b : Bool) :=
    Scheme.duplicate (S.L.kernel true) D (addAt p b s.1,addAt p b s.2)
  let g (z : Mark) := leg (S.pool false) f z (equalSign z)
  have he : S.push true D s = ((frame h n).tip true).E
      (fun v => ∑ i ∈ v.rest, g (v,i)) := by
    rw [← hs]
    apply Law.E_congr
    intro v
    apply sum_congr rfl
    intro i hi
    apply Law.E_congr
    intro p
    simp only [Scheme.duplicate,Scheme.insertAt,Scheme.scatter,add_send v hi,f]
  have hu : (fun p => f p true + f p false) =
      both (Scheme.duplicate (S.L.kernel true) D) s := by
    funext p; exact add_comm _ _
  rw [he,shifted h n g]
  unfold g
  rw [average_leg,hu]
  ring

end ThreeSat.Approximation
