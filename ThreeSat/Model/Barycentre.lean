module
public import ThreeSat.Model.Proportions
import all ThreeSat.Model.Proportions
public import ThreeSat.Model.UniformDelta
import all ThreeSat.Model.UniformDelta
@[expose] public section


/-! The mean of every empirical posterior law converges uniformly to
its prescribed prior. In particular no extraction of a random
subsequence is needed for this part. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def bary (Q : T.Array) (u : T.Kind) := (Q u).bind id
def balanced (Q : T.Array) (δ : ℝ) :=
  ∀ (u : T.Kind) (i : T.P.I), |(T.bary Q u).atom i - (T.P.refLaw u.2).atom i| ≤ δ

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem pools :
    ∀ᶠ b in atTop, ∀ g, 0 < (T.seen W b).atom g → ∀ k,
      (T.leftPool k g).Nonempty ∧ (T.rightPool k g).Nonempty := by
  obtain ⟨c,hc,hb⟩ := h.largePool
  filter_upwards [hb] with b h' g hg k
  have ht : 0 < c*((b:ℝ)^8+1) := by positivity
  exact ⟨card_pos.mp (Nat.cast_pos.mp (ht.trans_le (h' g hg k).1)),
    card_pos.mp (Nat.cast_pos.mp (ht.trans_le (h' g hg k).2))⟩

theorem bary_left (k : T.P.K) (i : T.P.I) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b in atTop, ∀ g, 0 < (T.seen W b).atom g →
      |(T.bary (T.empirical W b g) (true,k)).atom i - (T.P.refLaw k).atom i| ≤ δ := by
  have hh := Metric.tendsto_nhds.mp (h.scales.composition k i) δ hd
  filter_upwards [eventually_across.mp hh,h.ordinary,h.pools,W.cut_pos] with b hb ho hp hc g hg
  have e := left_barycentre hg (fun z hz => (ho z hz).2.2) k (hp _ hg k).1 i
  rw [bary,Law.bind_atom]
  simp only [id_eq,e]
  conv_lhs => arg 1; rhs; rw [← (T.posterior W b g).E_const ((T.P.refLaw k).atom i)]
  rw [← Law.E_sub]
  refine (Law.E_abs _ _).trans <| Law.E_le _ fun z hz => ?_
  have h' := (posterior_cases hg hz).1
  simpa only [Real.dist_eq] using (hb _ (hc _ (sample_cases h').1)).le

theorem bary_right (k : T.P.K) (i : T.P.I) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b in atTop, ∀ g, 0 < (T.seen W b).atom g →
      |(T.bary (T.empirical W b g) (false,k)).atom i - (T.P.refLaw k).atom i| ≤ δ := by
  filter_upwards [h.flip.bary_left k i hd,h.flip_sample] with b hb he g hg
  have hp : 0 < (T.flip.seen W b).atom (T.reversePublic g) := by
    obtain ⟨z,hz,rfl⟩ := seen_cases hg
    unfold seen; rw [he,← T.flip_show]
    exact (hz.trans_le ((T.sample W b).atom_le_map _ _)).trans_le (Law.atom_le_map _ _ _)
  have H := hb _ hp
  rw [flip_empirical he hg] at H
  exact H

theorem barycentre {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b in atTop, ∀ Q, 0 < (T.randomArray W b).atom Q → T.balanced Q δ := by
  filter_upwards [eventually_all.mpr fun k => eventually_all.mpr fun i => h.bary_left k i hd,
    eventually_all.mpr fun k => eventually_all.mpr fun i => h.bary_right k i hd]
    with b hl hr Q hQ u i
  obtain ⟨g,hg,rfl⟩ := (Law.atom_map_pos _ _ _).mp hQ
  rcases u with ⟨v,k⟩
  cases v
  · exact hr k i g hg
  · exact hl k i g hg

end Runs

end Template
end ThreeSat.Model
