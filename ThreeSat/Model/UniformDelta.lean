module
public import ThreeSat.Model.Delta
import all ThreeSat.Model.Delta
@[expose] public section


/-! Removing the mask is uniform over all empirical arrays. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def Vchange (ε : ℝ) :=
  ∑ a, T.L.mass a * ∑ j : T.L.Pattern a,
    |T.L.mask ε j - T.L.mask 0 j| * (T.starRequest j).ceiling
def Echange (ε : ℝ) :=
  ∑ k, |(1-ε)*T.P.mass k - (1-0)*T.P.mass k| * (T.pairRequest k).ceiling
def changeCost (ε : ℝ) := T.Vchange ε + T.flip.Vchange ε + T.Echange ε

theorem Vchange_bound (ε : ℝ) (Q : T.Array) :
    |T.verticesScore ε Q - T.verticesScore 0 Q| ≤ T.Vchange ε := by
  rw [verticesScore,verticesScore,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (T.L.pos _),maskedScore,maskedScore,← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (T.L.pos _).le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left ((T.starRequest j).toRequest.score_bound Q) (abs_nonneg _)

theorem Echange_bound (ε : ℝ) (Q : T.Array) :
    |T.edgesScore ε Q - T.edgesScore 0 Q| ≤ T.Echange ε := by
  rw [edgesScore,edgesScore,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left ((T.pairRequest k).toRequest.score_bound Q) (abs_nonneg _)

theorem change_bound (ε : ℝ) (Q : T.Array) :
    |T.balanceScore ε Q - T.delta Q| ≤ T.changeCost ε := by
  unfold delta balanceScore changeCost
  rw [sub_sub_sub_comm,add_sub_add_comm]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (T.Vchange_bound _ _) (T.flip.Vchange_bound _ _)))
    (T.Echange_bound _ _))

theorem maskCont {a : T.L.A} (j : T.L.Pattern a) :
    Continuous (fun ε => T.L.mask ε j) :=
  ((continuous_const.sub continuous_id).pow _).mul (continuous_id.pow _)

theorem Vcont : Continuous T.Vchange := by
  apply continuous_finset_sum
  intro a _
  apply continuous_const.mul
  apply continuous_finset_sum
  intro j _
  exact ((T.maskCont j).sub continuous_const).abs.mul continuous_const

theorem Econt : Continuous T.Echange := by
  apply continuous_finset_sum
  intro k _
  exact (((continuous_const.sub continuous_id).mul continuous_const).sub continuous_const).abs.mul
    continuous_const

theorem change_limit : Tendsto T.changeCost (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous T.changeCost := (T.Vcont.add T.flip.Vcont).add T.Econt
  have hz : T.changeCost 0 = 0 := by simp [changeCost,Vchange,Echange]
  have H := hc.tendsto 0
  rw [hz] at H
  exact H.mono_left nhdsWithin_le_nhds

def vertexBound := ∑ a, T.L.mass a * (T.starRequest (T.L.full a)).ceiling
def edgeBound := ∑ k, T.P.mass k * (T.pairRequest k).ceiling
def deltaBound := T.vertexBound + T.flip.vertexBound + T.edgeBound

theorem vertex_bound (Q : T.Array) : |T.verticesScore 0 Q| ≤ T.vertexBound := by
  rw [vertices_zero]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul,abs_of_pos (T.L.pos _)]
  exact mul_le_mul_of_nonneg_left
    ((T.starRequest (T.L.full a)).toRequest.score_bound Q) (T.L.pos _).le

theorem edge_bound (Q : T.Array) : |T.edgesScore 0 Q| ≤ T.edgeBound := by
  rw [edgesScore]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [sub_zero,one_mul,abs_mul,abs_of_pos (T.P.pos _)]
  exact mul_le_mul_of_nonneg_left ((T.pairRequest k).toRequest.score_bound Q) (T.P.pos _).le

theorem delta_bound (Q : T.Array) : |T.delta Q| ≤ T.deltaBound :=
  (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (T.vertex_bound Q) (T.flip.vertex_bound _)))
    (T.edge_bound Q))

def MeanBound (D : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ W : Window T.C, T.Runs W ε → ∀ᶠ b in atTop, T.expected W b ≤ D + δ

variable {T} {D : ℝ}

theorem MeanBound.charges (h : T.MeanBound D) : T.ChargeBound T.pins D := by
  intro δ hd
  have hh : 0 < δ/3 := by positivity
  filter_upwards [h _ hh,T.change_limit.eventually (gt_mem_nhds hh)] with ε he hc W hw
  filter_upwards [he W hw, hw.charges.eventually (gt_mem_nhds hh)] with b hb h'
  have hu := (T.randomArray W b).E_le (fun Q _ => (le_abs_self _).trans (T.change_bound ε Q))
  rw [Law.E_sub] at hu
  unfold expected at hb
  linarith only [hb,h',hu,hc]

theorem MeanBound.cheap (h : T.MeanBound D) : T.Cheap D :=
  h.charges.cheap T.small


end Template
end ThreeSat.Model
