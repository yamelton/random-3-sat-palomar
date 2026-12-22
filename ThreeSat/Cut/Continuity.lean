module
public import ThreeSat.Cut.One
import all ThreeSat.Cut.One
@[expose] public section


/-! Continuity in the observation channels. The bounds depend only on
the alphabet of the hidden variable and are uniform in the observations. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}


def logCharge (τ : ℝ) := 4 * (-log τ)

theorem logCharge_nn {τ : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1) : 0 ≤ logCharge τ :=
  mul_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2))

theorem info_change {Y O : Type} {τ : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1)
    (P Q : Law Y) (K J : Y → Law O) :
    info P K - info Q J ≤ ((P.support.card:ℝ) + Q.support.card) * τ +
      logCharge τ * (P.joint K).tv (Q.joint J) := by
  have he := (P.joint K).MI_continuity (Q.joint J) ht.1 ht.2 Prod.snd Prod.fst
  rwa [Law.MI_symm,Law.MI_symm (Q.joint _),Law.joint_fst,Law.joint_fst] at he

theorem info_channel {Y O : Type} {τ : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1)
    (P : Law Y) (K J : Y → Law O) :
    info P K - info P J ≤ 2*τ*P.support.card +
      logCharge τ * P.E (fun y => (K y).tv (J y)) := by
  refine (info_change ht P P K J).trans_eq ?_
  rw [Law.tv_joint]
  ring

namespace Plant
variable (G : Plant)
def budget (b : Bool) := (G.stars b).E fun a => ((G.colour b a).support.card:ℝ)

theorem deviation_symm (K J : Kernel M) : G.deviation K J = G.deviation J K :=
  Law.E_congr _ fun _ => Law.tv_comm _ _

theorem deviation_add (K J V : Kernel M) :
    G.deviation K V ≤ G.deviation K J + G.deviation J V := by
  rw [deviation,deviation,deviation,← Law.E_add]
  exact Law.E_mono _ fun _ => Law.tv_triangle _ _ _

theorem star_change {τ : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1) (b : Bool) (K J : Kernel M) :
    G.starMI b K - G.starMI b J ≤
      2*τ*G.budget b + logCharge τ * (intensity G.beta b * G.deviation K J) := by
  rw [starMI,starMI,← Law.E_sub,budget,deviation,tags,keys,← G.balance b,
    Law.E_joint,stars,← Law.E_scale,← Law.E_scale,← Law.E_add]
  apply Law.E_mono
  intro a
  refine (info_channel ht _ _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (logCharge_nn ht)))
  exact Law.E_mono _ fun _ => Law.batch_tv _ _

theorem edge_change {τ : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1) (K L A B : Kernel M) :
    G.edgeMI K L - G.edgeMI A B ≤
      2*τ*3 + logCharge τ * (G.deviation K A + G.deviation L B) := by
  rw [edgeMI,edgeMI,← Law.E_sub,deviation,deviation,← Law.E_add,tags,Law.E_joint,
    ← Law.E_scale,← G.keys.E_const (2*τ*3),← Law.E_add]
  apply Law.E_mono
  intro k
  refine (info_channel ht _ _ _).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_
    (logCharge_nn ht)))
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ht.1.le)
    exact_mod_cast ((card_le_univ (G.state k).support).trans_eq (by decide : Fintype.card State = 3))
  · exact Law.E_mono _ fun _ => Law.tv_prod _ _ _ _

def complexity := 2 * (3 * G.beta + G.budget true + G.ratio * G.budget false)

theorem change {τ : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1) (K L A B : Kernel M) :
    G.totalMI K L - G.totalMI A B ≤ G.complexity * τ +
      (2*G.beta*logCharge τ) * (G.deviation K A + G.deviation L B) := by
  have he := mul_le_mul_of_nonneg_left (G.edge_change ht K L A B) G.pos.le
  have hs := G.star_change ht true B L
  have hc := mul_le_mul_of_nonneg_left (G.star_change ht false A K) (G.mass_pos false).le
  rw [G.deviation_symm B L] at hs
  rw [G.deviation_symm A K] at hc
  simp only [Frame.mass,Frame.ratio,intensity,if_true,Bool.false_eq_true,if_false] at hs hc
  unfold totalMI complexity Frame.ratio
  linarith only [hs,hc,he]

end Plant

end ThreeSat.Network
