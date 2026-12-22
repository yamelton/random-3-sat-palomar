module
public import ThreeSat.Law.Pairs
import all ThreeSat.Law.Pairs
@[expose] public section


/-!
A public deletion identity for arbitrary finite experiments. The
auxiliary label can record a distinguished edge. In a vertex deletion
at a fixed rank it is constant. The profile mixture correction depends
only on the number of profiles.
-/

open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity
variable {Ω Θ G A Z I : Type*}

def cost (K : Θ → Law G) (code : Θ → ℝ) (t : Θ) := code t - (K t).H
def publicCost (w : Law Θ) (K : Θ → Law G) (code : Θ → ℝ) := w.E code - (w.bind K).H

theorem profile_identity (w : Law Θ) (K : Θ → Law G) (code : Θ → ℝ) :
    w.E (cost K code) = publicCost w K code + (w.joint K).MI Prod.fst Prod.snd := by
  rw [Law.MI_kernel,publicCost,cost_def]
  ring
where
  cost_def : w.E (cost K code) = w.E code - w.E (fun t => (K t).H) :=
    w.E_sub code (fun t => (K t).H)

theorem shift_bound (w₁ w₀ : Law Θ) (K : Θ → Law G) (code : Θ → ℝ)
    {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) :
    w₁.E (cost K code) - w₀.E (cost K code) ≤ publicCost w₁ K code - publicCost w₀ K code +
      (((w₁.support.card:ℝ)+w₀.support.card)*τ + 4*(-log τ)*w₁.tv w₀) := by
  rw [profile_identity,profile_identity]
  linarith only [w₁.mix_entropy K w₀ ht hu]

def charge (P : Law Ω) (g : Ω → G) (i : Ω → I) (U : G → Law I) :=
  (P.map g).E fun y => ((P.fiber g y).map i).KL (U y)

theorem charge_eq (P : Law Ω) (g : Ω → G) (i : Ω → I) (U : G → Law I)
    (hu : ∀ x, 0 < P.atom x → 0 < (U (g x)).atom (i x)) :
    charge P g i U = P.E (fun x => -log ((U (g x)).atom (i x))) - P.condH g i := by
  rw [← P.cond_E g (fun y x => -log ((U y).atom (i x))),Law.condH,← Law.E_sub]
  apply Law.E_congr_pos
  intro y hy
  have ha : ((P.fiber g y).map i).AC (U y) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := ((P.fiber g y).atom_map_pos i z).mp hz
    obtain ⟨hp,rfl⟩ := (P.fiber_pos g hy x).mp hx
    exact hu _ hp
  exact Law.KL_eq _ _ ha

/-- Conditions for an exact deletion. Only positive-probability samples occur
in the counting and decoding conditions. -/
structure Deletion (P : Law Ω) (K : Θ → Law G) (code : Θ → ℝ) (t₁ t₀ : Ω → Θ)
    (g₁ g₀ : Ω → G) (rank : Ω → A) (z : Ω → Z) (i : Ω → I) (U : G × Z → Law I)
    (bonus pattern : Ω → ℝ) : Prop where
  before : P.map g₁ = (P.map t₁).bind K
  after : P.map g₀ = (P.map t₀).bind K
  invertible : ∀ x y, 0 < P.atom x → 0 < P.atom y →
    ((g₁ x,rank x) = (g₁ y,rank y) ↔ ((g₀ x,z x),i x) = ((g₀ y,z y),i y))
  rank_entropy : P.condH g₁ rank = P.E bonus
  supported : ∀ x, 0 < P.atom x → 0 < (U (g₀ x,z x)).atom (i x)
  count : ∀ x, 0 < P.atom x → code (t₁ x) + bonus x - code (t₀ x) =
    -log ((U (g₀ x,z x)).atom (i x)) - log (pattern x)

variable {P : Law Ω} {K : Θ → Law G} {code : Θ → ℝ} {t₁ t₀ : Ω → Θ}
    {g₁ g₀ : Ω → G} {rank : Ω → A} {z : Ω → Z} {i : Ω → I} {U : G × Z → Law I}
    {bonus pattern : Ω → ℝ}

theorem Deletion.increment (h : Deletion P K code t₁ t₀ g₁ g₀ rank z i U bonus pattern) :
    publicCost (P.map t₁) K code - publicCost (P.map t₀) K code =
      charge P (fun x => (g₀ x,z x)) i U - P.condH g₀ z - P.E (fun x => log (pattern x)) := by
  have he := P.entropy_congr (fun x => (g₁ x,rank x)) (fun x => ((g₀ x,z x),i x)) h.invertible
  rw [P.chain,P.chain,P.chain,h.rank_entropy] at he
  have hc := P.E_congr_pos h.count
  rw [Law.E_sub,Law.E_add,Law.E_sub] at hc
  rw [publicCost,publicCost,← h.before,← h.after,Law.E_map,Law.E_map,charge_eq _ _ _ _ h.supported]
  unfold Law.entropy at he
  linarith only [he,hc]

theorem Deletion.upper (h : Deletion P K code t₁ t₀ g₁ g₀ rank z i U bonus pattern)
    {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) :
    P.E (fun x => cost K code (t₁ x) - cost K code (t₀ x)) ≤
      charge P (fun x => (g₀ x,z x)) i U - P.E (fun x => log (pattern x)) +
      ((((P.map t₁).support.card:ℝ)+(P.map t₀).support.card)*τ +
        4*(-log τ)*(P.map t₁).tv (P.map t₀)) := by
  rw [Law.E_sub]
  have hi := shift_bound (P.map t₁) (P.map t₀) K code ht hu
  rw [h.increment,Law.E_map,Law.E_map] at hi
  linarith only [hi,P.condH_nn g₀ z]

theorem Deletion.lower (h : Deletion P K code t₁ t₀ g₁ g₀ rank z i U bonus pattern)
    {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) :
    charge P (fun x => (g₀ x,z x)) i U - P.condH g₀ z - P.E (fun x => log (pattern x)) -
      ((((P.map t₁).support.card:ℝ)+(P.map t₀).support.card)*τ +
        4*(-log τ)*(P.map t₁).tv (P.map t₀)) ≤
      P.E (fun x => cost K code (t₁ x) - cost K code (t₀ x)) := by
  rw [Law.E_sub,← h.increment]
  have hi := shift_bound (P.map t₀) (P.map t₁) K code ht hu
  rw [Law.E_map,Law.E_map,Law.tv_comm (P.map t₀)] at hi
  linarith only [hi]

end ThreeSat.Cavity
