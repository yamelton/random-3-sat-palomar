module
public import ThreeSat.Model.Pair
import all ThreeSat.Model.Pair
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


variable {T} {ε : ℝ} {α : Type*} {l : Filter α} {A S : α → ℝ} {s : α → T.Profile}

theorem Scales.both (h : T.Scales ε l A S s) : ∀ᶠ z in l, T.both (s z) :=
  (h.openings.large h.size (fun i => mul_pos h.range.1 (T.P.active i).1) (fun _ => 1)).and
    (h.flip.openings.large h.size (fun i => mul_pos h.range.1 (T.P.active i).1) (fun _ => 1))

theorem Scales.proportion (h : T.Scales ε l A S s) (k : T.P.K) (i : T.P.I) :
    Tendsto (fun n => (collect T.P.f (T.openings (s n)) k:ℝ) / T.openings (s n) i) l
      (𝓝 (T.P.mass k/T.P.e i)) := by
  have H := (h.publicOpen k).lim.div (h.openings i).lim
    (mul_pos h.range.1 (T.P.active i).1).ne'
  rw [mul_div_mul_left _ _ h.range.1.ne'] at H
  refine H.congr' ?_
  filter_upwards [h.size.top.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

theorem Scales.pair (h : T.Scales ε l A S s) {k : T.P.K} (i : T.P.Colour k) :
    Tendsto (fun n => T.pairPrice i (s n)) l (𝓝 ((T.pairRequest k).weight i)) := by
  rw [pair_weight]
  simpa only [div_mul_div_comm,pairPrice] using!
    (h.proportion k i).mul (h.flip.proportion k i.val)

theorem pair_limit (T : Template) (k : T.P.K) : (T.pairRequest k).AccurateLimit := by
  apply Insertion.limit_of_formula (price := T.pairPrice) (collision := fun _ => 0)
  intro ε W hw d
  have h := hw.scales.moved d
  exact ⟨h.both.mono (fun _ hz => pair_formula hz k), h.pair, tendsto_const_nhds⟩


end Template
end ThreeSat.Model
