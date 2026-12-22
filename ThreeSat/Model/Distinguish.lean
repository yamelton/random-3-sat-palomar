module
public import ThreeSat.Model.StarCharge
import all ThreeSat.Model.StarCharge
public import ThreeSat.Model.Further
import all ThreeSat.Model.Further
@[expose] public section


/-!
Look at the last vertex of a fixed public class in the ordinary
window mixture. Its deletion has the same limiting law as the
independent insertion experiment. This also holds for the posterior
of the tuple and of the complete remaining hidden record.
-/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


abbrev Removed (a : T.L.A) := T.L.Row a × T.Record × T.Graph
abbrev Reading (a : T.L.A) := (T.Public × T.L.Pattern a) × T.Graph
abbrev Secret (a : T.L.A) := T.L.Tuple a × T.Record

def removeAt (a : T.L.A) (z : T.Record) : T.Removed a :=
  (T.picked a z.1 z.2.2,T.dropStar a z.1 z.2)
def hiddenAt (a : T.L.A) (w : T.Removed a) : T.Secret a := (w.1.1,w.2.1)
def readings (a : T.L.A) := T.starView a ∘ T.removeAt a
def removedLaw (W : Window T.C) (b : ℕ) (a : T.L.A) :=
  (T.sample W b).map (T.removeAt a)
def givenReading (W : Window T.C) (b : ℕ) (a : T.L.A) (g : T.Reading a) :=
  ((T.removedLaw W b a).fiber (T.starView a) g).map (T.hiddenAt a)
def idealReading (W : Window T.C) (b : ℕ) (a : T.L.A) (g : T.Reading a) :=
  (T.starRequest g.1.2).post W b g.1.1 g.2

def readingError (W : Window T.C) (b : ℕ) (a : T.L.A) (g : T.Reading a) :=
  (T.givenReading W b a g).tv (T.idealReading W b a g)

set_option maxHeartbeats 650000 in
theorem ideal_joint (W : Window T.C) (b : ℕ) (a : T.L.A) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    ((T.starDraw W b he a).map (T.starView a)).joint (T.idealReading W b a) =
      (T.starDraw W b he a).map (fun w => (T.starView a w,T.hiddenAt a w)) := by
  apply Law.ext
  intro f
  rw [T.star_by_pattern,Law.E_joint,Law.E_map,Law.E_map,Law.E_bind,Law.E_bind]
  apply Law.E_congr
  intro j
  let D := T.starRequest j
  let lift (q : T.Public × T.Graph) : T.Reading a := ((q.1,j),q.2)
  have H := congrArg (fun P : Law ((T.Public × T.Graph) × T.Secret a) =>
    P.E fun p => f (lift p.1,p.2)) (D.observed_eq W b)
  dsimp only at H
  rw [Law.E_map,Law.E_joint,Insertion.joint,← D.exposed,Law.E_map] at H
  simp only [Insertion.expose,Insertion.hidden,lift,D] at H
  simp only [Law.E_map,starView,starMark,Sample.view,Sample.item,hiddenAt,idealReading]
  exact H.symm

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem unbiased (a : T.L.A) :
    Tendsto (fun b => (T.sample W b).tv (T.drawVertex W T.pins a b).law) atTop (𝓝 0) := by
  have he := ((h.vertex_bias T.pins a).independent.plus W.cut_tv).lim
  refine squeeze_zero_norm' ?_ he
  filter_upwards with b
  let S := T.drawVertex W T.pins a b
  have hb : S.B.map Prod.fst = S.P.bias S.g := Law.joint_fst _ _
  have hx := S.B.tv_map ((W.weights b).prod (T.L.rows h.range a)) Prod.fst
  rw [Law.prod_fst,hb] at hx
  have hp := ((S.P.bias S.g).tv_triangle (W.weights b) (W.cut b)).trans
    (add_le_add_right hx _)
  have hs : T.sample W b = (W.cut b).joint (T.hidden (T.pins b)) := rfl
  change ‖(T.sample W b).tv S.law‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (Law.tv_range _ _).1,Law.tv_comm,
    hs,Sample.law]
  exact (Law.tv_joint_base _ _ _).le.trans hp

theorem removed (a : T.L.A) :
    Tendsto (fun b => (T.removedLaw W b a).tv (T.starDraw W b h.range a))
      atTop (𝓝 0) := by
  have he := (h.unbiased a).add (h.star_draws a)
  rw [zero_add] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [h.vertex_correct T.pins a] with b hb
  rw [Real.norm_eq_abs,abs_of_nonneg (Law.tv_range _ _).1,← hb.transport]
  exact (Law.tv_triangle _ _ _).trans (add_le_add_right
    (Law.tv_map _ _ (T.removeAt a)) _)

theorem reading_error (a : T.L.A) :
    Tendsto (fun b => (T.sample W b).E fun z =>
      T.readingError W b a (T.readings a z)) atTop (𝓝 0) := by
  have he := (h.removed a).const_mul 2
  rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards with b
  let P := T.removedLaw W b a
  let Q := T.starDraw W b h.range a
  have H := (P.map (T.starView a)).tv_posterior (Q.map (T.starView a))
    (T.givenReading W b a) (T.idealReading W b a)
  have hh : T.givenReading W b a = Cavity.posterior P (T.starView a) (T.hiddenAt a) := rfl
  rw [hh,Cavity.join_post,T.ideal_joint W b a h.range] at H
  have hn : 0 ≤ (T.sample W b).E (fun z => T.readingError W b a (T.readings a z)) :=
    Law.E_nonneg _ (fun _ => (Law.tv_range _ _).1)
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact H.trans (mul_le_mul_of_nonneg_left (P.tv_map Q _) (by norm_num))

end Runs

end Template
end ThreeSat.Model
