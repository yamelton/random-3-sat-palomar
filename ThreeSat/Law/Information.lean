module
public import ThreeSat.Law.Continuity
import all ThreeSat.Law.Continuity
@[expose] public section


/-! Chain rules, conditional information and stability under a change of law. -/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Δ Ξ : Type*} (P Q : Law Ω)

def MI (f : Ω → Γ) (g : Ω → Δ) := P.entropy g - P.condH f g
def CMI (f : Ω → Γ) (g : Ω → Δ) (s : Ω → Ξ) :=
  P.condH f s - P.condH (fun x => (f x,g x)) s

theorem entropy_swap (f : Ω → Γ) (g : Ω → Δ) :
    P.entropy (fun x => (f x,g x)) = P.entropy (fun x => (g x,f x)) :=
  P.entropy_congr _ _ fun _ _ _ _ => by simp [and_comm]

theorem condH_sub (f : Ω → Γ) (g : Ω → Δ) :
    P.condH f g = P.entropy (fun x => (f x,g x)) - P.entropy f := by
  rw [P.chain,add_sub_cancel_left]

theorem MI_symm (f : Ω → Γ) (g : Ω → Δ) : P.MI f g = P.MI g f := by
  rw [MI,MI,condH_sub,condH_sub,entropy_swap _ f g]
  ring

theorem MI_joint (f : Ω → Γ) (g : Ω → Δ) :
    P.MI f g = P.entropy f + P.entropy g - P.entropy (fun x => (f x,g x)) := by
  rw [MI,chain]
  ring

theorem MI_le (f : Ω → Γ) (g : Ω → Δ) : P.MI f g ≤ P.entropy g :=
  sub_le_self _ (P.condH_nn _ _)

theorem MI_kl (f : Ω → Γ) (g : Ω → Δ) :
    P.MI f g = (P.map fun x => (f x,g x)).KL ((P.map f).prod (P.map g)) := by
  have ha : (P.map fun x => (f x,g x)).AC ((P.map f).prod (P.map g)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (P.atom_map_pos (fun x => (f x,g x)) _).mp hz
    rw [prod_atom]
    exact mul_pos (hx.trans_le (P.atom_le_map f _)) (hx.trans_le (P.atom_le_map g _))
  rw [MI_joint,KL_eq _ _ ha,entropy_eq,entropy_eq,← E_add]
  congr 1
  apply P.E_congr_pos
  intro x hx
  dsimp only
  rw [prod_atom,log_mul (hx.trans_le (P.atom_le_map f _)).ne'
    (hx.trans_le (P.atom_le_map g _)).ne',neg_add]

theorem MI_nonneg (f : Ω → Γ) (g : Ω → Δ) : 0 ≤ P.MI f g := by
  rw [MI_kl]
  apply KL_nn
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (P.atom_map_pos (fun x => (f x,g x)) _).mp hz
  rw [prod_atom]
  exact mul_pos (hx.trans_le (P.atom_le_map f _)) (hx.trans_le (P.atom_le_map g _))

theorem condH_le (f : Ω → Γ) (g : Ω → Δ) : P.condH f g ≤ P.entropy g :=
  sub_nonneg.mp (P.MI_nonneg f g)

theorem CMI_mean (f : Ω → Γ) (g : Ω → Δ) (s : Ω → Ξ) :
    P.CMI f g s = (P.map f).E (fun y => (P.fiber f y).MI g s) := by
  have he : P.entropy (fun x => ((f x,g x),s x)) =
      P.entropy (fun x => (f x,(g x,s x))) :=
    entropy_congr _ _ _ fun x y _ _ => by simp [and_assoc]
  simp_rw [fun y => (P.fiber f y).MI_joint g s]
  rw [E_sub,E_add]
  change P.CMI f g s = P.condH f g + P.condH f s - P.condH f (fun x => (g x,s x))
  rw [CMI,condH_sub,condH_sub,condH_sub,condH_sub,he]
  ring

theorem CMI_nonneg (f : Ω → Γ) (g : Ω → Δ) (s : Ω → Ξ) : 0 ≤ P.CMI f g s := by
  rw [CMI_mean]
  exact E_nonneg _ (fun _ => MI_nonneg _ _ _)

theorem CMI_symm (f : Ω → Γ) (g : Ω → Δ) (s : Ω → Ξ) : P.CMI f g s = P.CMI f s g := by
  rw [CMI_mean,CMI_mean]
  exact E_congr _ fun _ => MI_symm _ _ _

theorem MI_continuity {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) (f : Ω → Γ) (g : Ω → Δ) :
    P.MI f g - Q.MI f g ≤
      ((P.map g).support.card + ((Q.map g).support.card:ℝ))*τ + 4*(-log τ)*P.tv Q := by
  have he := (P.map g).H_continuity (Q.map g) ht hu
  have hf := mul_le_mul_of_nonneg_left (P.tv_map Q g)
    (show 0 ≤ 2*(-log τ) from mul_nonneg (by norm_num) (neg_nonneg.mpr (log_nonpos ht.le hu)))
  have hg := Q.condH_continuity P ht hu f g
  rw [Q.tv_comm] at hg
  rw [MI,MI,entropy,entropy]
  linarith only [he,hf,hg]

end ThreeSat.Discrete.Law
