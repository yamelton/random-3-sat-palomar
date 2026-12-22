module
public import ThreeSat.Model.Star
import all ThreeSat.Model.Star
@[expose] public section

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


variable {T} {ε : ℝ} {a : T.L.A} {α : Type*} {l : Filter α} {A S : α → ℝ} {s : α → T.Profile}

theorem Scales.enough (h : T.Scales ε l A S s) : ∀ᶠ z in l, T.enough (s z) :=
  eventually_all.mpr fun y => h.flip.openings.large h.size
    (fun i => mul_pos h.range.1 (T.P.active i).1) (T.L.S.row y)

theorem Scales.star (h : T.Scales ε l A S s) (j : T.L.Pattern a) (y : T.L.Tuple a) :
    Tendsto (fun n => T.starPrice j y (s n)) l (𝓝 ((T.starRequest j).weight y)) := by
  have H := partner_limit T.P.f (a := T.L.S.tag y) (j := j.val)
    h.flip.openings.scaled h.flip.publicOpen.scaled h.size.top
    (fun i => mul_nonneg h.range.1.le (T.P.active i).1.le)
    (fun k => mul_nonneg h.range.1.le (T.P.pos k).le)
    (fun i _ => mul_pos h.range.1 (T.P.active _).1)
  have he : hist (T.P.f ∘ T.L.S.tag y) j.val = T.L.publicPart j := by
    rw [← collect_hist]
    exact T.L.removed_public (y,j)
  rw [he] at H
  rw [star_weight]
  simpa only [mul_div_mul_left _ _ h.range.1.ne',starPrice,Palette.inverse,
    Face.removed] using! H

theorem Scales.collision (h : T.Scales ε l A S s) (j : T.L.Pattern a) :
    Tendsto (fun n => T.starCollision j (s n)) l (𝓝 0) :=
  collision_limit (a := T.L.publicTag a) (j := j.val) h.flip.publicOpen.scaled h.size.top
    (fun k => mul_nonneg h.range.1.le (T.P.pos k).le)
    (fun _ _ => mul_pos h.range.1 (T.P.pos _))

theorem star_limit (j : T.L.Pattern a) : (T.starRequest j).AccurateLimit := by
  apply Insertion.limit_of_formula (price := T.starPrice j) (collision := T.starCollision j)
  intro ε W hw d
  have h := hw.scales.moved d
  exact ⟨h.enough.mono (fun _ hz => star_formula hz j), h.star j, h.collision j⟩


end Template
end ThreeSat.Model
