module
public import ThreeSat.Binary.Priors
import all ThreeSat.Binary.Priors
@[expose] public section


/-! Uniform change-of-prior estimate. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}


theorem prior_change {τ : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1) {P Q : Law Y}
    {C : ℝ} (hp : (P.support.card:ℝ) ≤ C) (hq : (Q.support.card:ℝ) ≤ C)
    (K : Y → Law Γ) :
    info P K - info Q K ≤ 2*τ*C + logCharge τ * P.tv Q := by
  have he := info_change ht P Q K K
  rw [Law.tv_joint_base] at he
  refine he.trans (add_le_add ?_ le_rfl)
  nlinarith only [hp,hq,ht.1]

theorem state_size (P : Law State) : (P.support.card:ℝ) ≤ 3 := by
  exact_mod_cast ((card_le_univ P.support).trans_eq (by decide : Fintype.card State = 3))

namespace Construction
open Plant
variable {M : Type} (S : Scheme) (n : ℕ) (L : Message M)

variable {τ B : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1)
include ht

theorem pair_change :
    (S.pairs n).E (edgeAt S n L) - (S.pairs n).E (nominalEdge S n L) ≤
      2*τ*3 + logCharge τ * edgeTV S n := by
  rw [← Law.E_sub,edgeTV,← Law.E_scale,← (S.pairs n).E_const (2*τ*3),← Law.E_add]
  apply Law.E_mono; intro k
  rw [edgeAt,nominalEdge,← Law.E_sub,← Law.E_scale,← (S.estimated n false k.2).E_const (2*τ*3),
    ← Law.E_add]
  exact Law.E_mono _ fun _ => prior_change ht (state_size _) (state_size _) _

theorem central_change (hb : Bounded S B) :
    (S.classes true n).E (nominal S n L) - (S.classes true n).E (extended S n L) ≤
      2*τ*B + logCharge τ * siteTV S n := by
  have he : (S.classes true n).E (fun x => (5:ℝ)^x.1.n) ≤ B := by
    simp only [Frame.classes,Law.E_joint,Law.E_const]; exact hb.usual _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) ht.1.le)) le_rfl)
  rw [← Law.E_sub,siteTV,← Law.E_scale,← Law.E_scale,← Law.E_add]
  apply Law.E_mono; intro x
  rw [nominal,extended,← Law.E_sub,← Law.E_scale,← (asking S n x).E_const (2*τ*5^x.1.n),
    ← Law.E_add]
  apply Law.E_mono; intro u
  rw [Law.tv_comm]
  exact prior_change ht (padded_count _ _ (fun _ hc => padded_tuple _ _ _ hc))
    (paint_card S true n x) _

theorem factor_change (hb : Bounded S B) :
    (S.classes false n).E (fun x =>
      info (S.fitted false n x) (read false x.1 (Lrow S n L x))) -
    (S.classes false n).E (fun x =>
      info (S.paint false n x) (read false x.1 (Lrow S n L x))) ≤
      2*τ*B + logCharge τ * S.starErr false n := by
  have he : (S.classes false n).E (fun x => (5:ℝ)^x.1.n) ≤ B := by
    simp only [Frame.classes,Law.E_joint,Law.E_const]; exact hb.usual _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) ht.1.le)) le_rfl)
  rw [← Law.E_sub,Scheme.starErr,← Law.E_scale,← Law.E_scale,← Law.E_add]
  apply Law.E_mono; intro x
  rw [Law.tv_comm]
  exact prior_change ht (fit_card _ _ _ _) (paint_card _ _ _ _) _

def difference (B : ℝ) :=
  B * edgeTV S n + siteTV S n + B * S.starErr false n

theorem uniform (hb : Bounded S B) (h : Tied L) :
    (S.build n).totalMI (inward true L) (inward false (right S n L)) ≤
      functional S.toFrame ((experiments S n L).bind Box.law) +
      (B * balanceLoss S n + logCharge τ * difference S n B) +
      common B * τ := by
  have hl := logCharge_nn ht
  have he := (mul_le_mul_of_nonneg_left (pair_change S n L ht) S.pos.le).trans
    (mul_le_mul_of_nonneg_right hb.beta (by
      have hh : 0 ≤ edgeTV S n := Law.E_nonneg _ fun _ =>
        Law.E_nonneg _ fun _ => (Law.tv_range _ _).1
      have hh' := ht.1; positivity))
  have hs := central_change S n L ht hb
  have hf := (mul_le_mul_of_nonneg_left (factor_change S n L ht hb) (S.mass_pos false).le).trans
    (mul_le_mul_of_nonneg_right hb.ratio (by
      have hh : 0 ≤ S.starErr false n := Law.E_nonneg _ fun _ => (Law.tv_range _ _).1
      have hh' := ht.1; have hh'' := hb.pos; positivity))
  have hx := cost_bound S n hb _ (base_rate S n L)
  rw [cost_ideal] at hx
  rw [cost_read S n h]
  change S.ratio * _ ≤ _ at hf
  unfold difference common
  linarith only [he,hs,hf,hx,mul_nonneg hb.pos.le ht.1.le]

end Construction
end ThreeSat.Binary


