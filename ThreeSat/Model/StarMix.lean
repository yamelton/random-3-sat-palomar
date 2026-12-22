module
public import ThreeSat.Model.Mixture
import all ThreeSat.Model.Mixture
public import ThreeSat.Model.StarLimit
import all ThreeSat.Model.StarLimit
@[expose] public section


/-! Disintegrate the insertion experiment by its public mask. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

open ThreeSat.Cavity

def starDraw (W : Window T.C) (b : ℕ) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (a : T.L.A) :=
  T.withMark W b (T.L.rows he a) (fun w => (T.starRequest w.2).kernel w.1)

def starMark {a : T.L.A} (j : T.L.Pattern a)
    (w : T.L.Tuple a × T.Record × T.Graph) := ((w.1,j),w.2)

def starView (a : T.L.A) (w : T.L.Row a × T.Record × T.Graph) :=
  (Sample.view T.showAll Prod.snd w,Sample.item w)

def starBase (W : Window T.C) (b : ℕ) {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (a : T.L.A) :=
  (T.seen W b).prod (T.L.masks he a)
def starAct (W : Window T.C) (b : ℕ) (a : T.L.A) (q : T.Public × T.L.Pattern a) :=
  (T.starRequest q.2).actual W b q.1
def starBound (a : T.L.A) := ∑ j : T.L.Pattern a, (T.starRequest j).bound
theorem star_le {a : T.L.A} (j : T.L.Pattern a) :
    (T.starRequest j).bound ≤ T.starBound a :=
  single_le_sum (f := fun j : T.L.Pattern a => (T.starRequest j).bound)
    (fun j _ => zero_le_one.trans (T.starRequest j).toRequest.one_le) (mem_univ j)

theorem one_star (a : T.L.A) : 1 ≤ T.starBound a :=
  (T.starRequest (T.L.full a)).toRequest.one_le.trans (T.star_le _)

theorem star_by_pattern (W : Window T.C) (b : ℕ) {ε : ℝ}
    (he : ε ∈ Set.Ioo (0:ℝ) 1) (a : T.L.A) :
    T.starDraw W b he a = (T.L.masks he a).bind fun j =>
      ((T.starRequest j).draw W b).map (T.starMark j) := by
  apply Law.ext
  intro f
  simp only [starDraw,withMark,Face.rows,Law.E_bind,Law.E_prod,Law.E_map,
    Law.E_joint,Insertion.draw,starMark]
  rw [Law.E_comm]
  rfl

set_option maxHeartbeats 800000 in
theorem star_observed (W : Window T.C) (b : ℕ) {ε : ℝ}
    (he : ε ∈ Set.Ioo (0:ℝ) 1) (a : T.L.A) :
    (T.starDraw W b he a).map (T.starView a) =
      (T.starBase W b he a).joint (T.starAct W b a) := by
  apply Law.ext
  intro f
  rw [T.star_by_pattern,Law.E_map,Law.E_bind,Law.E_joint,starBase,Law.E_prod,Law.E_comm (T.seen W b)]
  apply Law.E_congr
  intro j
  have H := congrArg (fun P : Law (T.Public × T.Graph) => P.E fun p => f ((p.1,j),p.2))
    ((T.starRequest j).exposed W b)
  simp only [Law.E_map,Law.E_joint,Insertion.expose] at H
  simp only [Law.E_map,starMark,starView,Sample.view,Sample.item,starAct]
  exact H

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem star_draws (a : T.L.A) :
    Tendsto (fun b => (T.drawVertex W T.pins a b).draws.tv
      (T.starDraw W b h.range a)) atTop (𝓝 0) := by
  exact mixed_limit (h.vertex_bias T.pins a) T.jump
    (fun w => (T.starRequest w.2).kernel w.1)
    (fun x w z => Law.draw (T.lists w x z.2.2))
    (fun x w z he => by subst x; rfl)

theorem star_cap (a : T.L.A) :
    ∀ᶠ b in atTop, let L := (T.drawVertex W T.pins a b).draws
      Capped (L.map (Sample.view T.showAll Prod.snd))
        (Cavity.posterior L (Sample.view T.showAll Prod.snd) Sample.item)
          (T.vertexUniform a) (T.starBound a) := by
  apply moved_cap (T := T) (W := W) (P := fun b => (T.drawVertex W T.pins a b).B)
    T.jump (fun w => (T.starRequest w.2).kernel w.1)
    (fun x w z => Law.draw (T.lists w x z.2.2)) (fun x w z he => by subst x; rfl)
    Prod.snd (T.vertexUniform a)
  · filter_upwards [h.vertex_correct T.pins a] with b hb x hx
    exact (T.trim_pos (hb.starts _ hx).2).1
  · intro w
    filter_upwards [Insertion.AccurateLimit.moved (D := T.starRequest w.2) (star_limit w.2) h (T.jump w)] with b hb x hx z hz
    exact (hb x hx z hz w.1).mono (T.star_le _)

end Runs

end Template
end ThreeSat.Model
