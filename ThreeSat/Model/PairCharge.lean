module
public import ThreeSat.Model.Mixture
import all ThreeSat.Model.Mixture
public import ThreeSat.Model.PairLimit
import all ThreeSat.Model.PairLimit
@[expose] public section


/-! The edge deletion entropy charge is the expected edge score. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

open ThreeSat.Cavity
namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem pair_draws (k : T.P.K) :
    Tendsto (fun b => (T.drawEdge W T.pins k b).draws.tv
      ((T.pairRequest k).draw W b)) atTop (𝓝 0) := by
  exact mixed_limit (h.edge_bias T.pins k) (fun i => unitCount (T.e i))
    (T.pairRequest k).kernel (fun x i z => T.choosePair x i z.2.2)
    (fun x i z he => by subst x; rfl)

theorem pair_cap (k : T.P.K) :
    ∀ᶠ b in atTop, let L := (T.drawEdge W T.pins k b).draws
      Capped (L.map (Sample.view T.showAll (fun _ => ())))
        (Cavity.posterior L (Sample.view T.showAll (fun _ => ())) Sample.item)
          (T.edgeUniform k) (T.pairRequest k).bound := by
  apply moved_cap (T := T) (W := W) (P := fun b => (T.drawEdge W T.pins k b).B)
    (fun i => unitCount (T.e i)) (T.pairRequest k).kernel
    (fun x i z => T.choosePair x i z.2.2) (fun x i z he => by subst x; rfl)
    (fun _ => ()) (T.edgeUniform k)
  · filter_upwards [h.edge_correct T.pins k] with b hb x hx
    exact (T.trim_pos (hb.starts _ hx).2).1
  · intro i
    filter_upwards [Insertion.AccurateLimit.moved (D := T.pairRequest k) (T.pair_limit k) h (unitCount (T.e i))] with b hb x hx z hz
    exact hb x hx z hz i

set_option maxHeartbeats 700000 in
theorem pair_fee (k : T.P.K) :
    Tendsto (fun b => T.edgeFee (W.weights b) (W.keep b) (T.pins b) k -
      (T.pairRequest k).increment W b) atTop (𝓝 0) := by
  let D := T.pairRequest k
  let f (z : T.P.Colour k × T.Record × T.Wire) :=
    (Sample.view T.showAll (fun _ => ()) z,Sample.item z)
  let Q (b : ℕ) := (T.seen W b).map (fun g => (g,()))
  let K (b : ℕ) (g : T.Public × Unit) := D.actual W b g.1
  have he (b : ℕ) : (D.draw W b).map f = (Q b).joint (K b) := by
    let u (z : T.Public × T.Wire) := ((z.1,()),z.2)
    change ((D.draw W b).map (Insertion.expose (T := T))).map u = _
    rw [D.exposed]
    apply Law.ext
    intro test
    simp only [Law.E_map,Law.E_joint,K,Q,u]
  have hc : ∀ᶠ b in atTop, Capped (Q b) (K b) (T.edgeUniform k) D.bound := by
    filter_upwards [Insertion.AccurateLimit.capped (D := T.pairRequest k) (T.pair_limit k) h] with b hb g hg
    obtain ⟨y,hy,rfl⟩ := (Law.atom_map_pos _ _ _).mp hg
    exact hb y hy
  have ht := tv_observed (h.pair_draws k) (fun _ => f)
  change Tendsto (fun b => ((T.drawEdge W T.pins k b).draws.map f).tv
    ((D.draw W b).map f)) atTop (𝓝 0) at ht
  simp_rw [he] at ht
  have H := charge_limit (P := fun b => (T.drawEdge W T.pins k b).draws)
    (Q := Q) (K := K) (U := T.edgeUniform k) D.toRequest.one_le (h.pair_cap k) hc ht
  simp only [average,Q,K,Law.E_map] at H
  exact H

theorem pair_charge (k : T.P.K) :
    Tendsto (fun b => T.edgeCharge W T.pins k b -
      (1-ε)*T.P.mass k * (T.seen W b).E
        (fun g => (T.pairRequest k).score (T.empirical W b g))) atTop (𝓝 0) := by
  have hx := (h.pair_fee k).add (Insertion.AccurateLimit.score (D := T.pairRequest k) (T.pair_limit k) h)
  simp only [sub_add_sub_cancel,zero_add] at hx
  apply charge_weight (h.edge_bias T.pins k).size.lim hx
    (B := (T.pairRequest k).ceiling)
  exact Eventually.of_forall fun _ => (Law.E_abs _ _).trans
    (Law.E_le _ fun _ _ => (T.pairRequest k).toRequest.score_bound _)

end Runs

end Template
end ThreeSat.Model
