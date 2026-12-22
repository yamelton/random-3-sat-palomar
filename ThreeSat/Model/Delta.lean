module
public import ThreeSat.Model.PairCharge
import all ThreeSat.Model.PairCharge
public import ThreeSat.Model.StarCharge
import all ThreeSat.Model.StarCharge
public import ThreeSat.Model.Reversal
import all ThreeSat.Model.Reversal
@[expose] public section


/-! The three contributions to the entropy cost. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def verticesScore (ε : ℝ) (Q : T.Array) :=
  ∑ a, T.L.mass a * T.maskedScore a ε Q
def edgesScore (ε : ℝ) (Q : T.Array) :=
  ∑ k, (1-ε)*T.P.mass k * (T.pairRequest k).score Q
def balanceScore (ε : ℝ) (Q : T.Array) :=
  T.verticesScore ε Q + T.flip.verticesScore ε (T.reverseArray Q) - T.edgesScore ε Q

def delta (Q : T.Array) := T.balanceScore 0 Q
def randomArray (W : Window T.C) (b : ℕ) := (T.seen W b).map (T.empirical W b)
def expected (W : Window T.C) (b : ℕ) := (T.randomArray W b).E T.delta

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem stars :
    Tendsto (fun b => (∑ a, T.starCharge W T.pins a b) -
      (T.randomArray W b).E (T.verticesScore ε)) atTop (𝓝 0) := by
  have H := tendsto_finset_sum univ fun a _ => h.star_charge a
  simpa only [sum_const_zero,sum_sub_distrib,randomArray,verticesScore,Law.E_map,
    Law.E_sum,Law.E_scale] using H

theorem flipped_stars :
    Tendsto (fun b => (∑ a, T.flip.starCharge W (T.reversePins ∘ T.pins) a b) -
      (T.randomArray W b).E (fun Q => T.flip.verticesScore ε (T.reverseArray Q)))
      atTop (𝓝 0) := by
  rw [T.reverse_pins]
  apply h.flip.stars.congr'
  filter_upwards [h.flip_mean (T.flip.verticesScore ε)] with b hb
  exact congrArg (_ - ·) hb

theorem pairs :
    Tendsto (fun b => (∑ k, T.edgeCharge W T.pins k b) -
      (T.randomArray W b).E (T.edgesScore ε)) atTop (𝓝 0) := by
  have H := tendsto_finset_sum univ fun k _ => h.pair_charge k
  simpa only [sum_const_zero,sum_sub_distrib,randomArray,edgesScore,Law.E_map,
    Law.E_sum,Law.E_scale] using H

theorem charges :
    Tendsto (fun b => T.charges W T.pins b - (T.randomArray W b).E (T.balanceScore ε))
      atTop (𝓝 0) := by
  have H := (h.stars.add h.flipped_stars).sub h.pairs
  rw [add_zero,sub_zero] at H
  refine H.congr (fun b => ?_)
  unfold Template.charges balanceScore
  rw [Law.E_sub,Law.E_add]
  ring

end Runs

theorem mask_zero (a : T.L.A) (j : T.L.Pattern a) :
    T.L.mask 0 j = ind (j = T.L.full a) := by
  by_cases h : j = T.L.full a
  · subst j
    simp [Face.mask,Face.full]
  · have hl := card_lt_card (show j.val ⊂ T.L.all a from
      ⟨T.L.allowed j,fun h' => h (Subtype.ext (Subset.antisymm (T.L.allowed j) h'))⟩)
    rw [Face.mask,zero_pow (Nat.sub_pos_of_lt hl).ne',mul_zero,ind_false h]

theorem masked_zero (a : T.L.A) (Q : T.Array) :
    T.maskedScore a 0 Q = (T.starRequest (T.L.full a)).score Q := by
  simp [maskedScore,mask_zero,ind]

theorem vertices_zero (Q : T.Array) :
    T.verticesScore 0 Q = ∑ a, T.L.mass a * (T.starRequest (T.L.full a)).score Q := by
  simp only [verticesScore,masked_zero]

theorem delta_eq (Q : T.Array) :
    T.delta Q = (∑ a, T.L.mass a * (T.starRequest (T.L.full a)).score Q) +
      (∑ a, T.R.mass a * (T.flip.starRequest (T.R.full a)).score (T.reverseArray Q)) -
      (∑ k, T.P.mass k * (T.pairRequest k).score Q) := by
  rw [delta,balanceScore,vertices_zero,vertices_zero,edgesScore]
  simp only [sub_zero,one_mul]
  rfl


end Template
end ThreeSat.Model
