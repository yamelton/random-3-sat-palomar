module
public import ThreeSat.Law.Information
import all ThreeSat.Law.Information
@[expose] public section


open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Δ Ξ : Type*} (P : Law Ω) (K : Ω → Law Γ)

theorem joint_fst : (P.joint K).map Prod.fst = P := by
  ext f
  simp

theorem joint_snd : (P.joint K).map Prod.snd = P.bind K := rfl
@[simp] theorem prod_fst (Q : Law Γ) : (P.prod Q).map Prod.fst = P := P.joint_fst _
@[simp] theorem prod_snd (Q : Law Γ) : (P.prod Q).map Prod.snd = Q := by ext f; simp

theorem joint_H : (P.joint K).H = P.H + P.E (fun x => (K x).H) := by
  rw [H,E_joint,H,← E_add]
  apply E_congr_pos
  intro x hx
  rw [H,← (K x).E_const (-log (P.atom x)),← E_add]
  apply E_congr_pos
  intro y hy
  rw [joint_atom,log_mul hx.ne' hy.ne',neg_add]

theorem prod_H (Q : Law Γ) : (P.prod Q).H = P.H + Q.H := by
  rw [prod,joint_H,E_const]

theorem MI_map (f : Ω → Γ) (g : Ω → Δ) : P.MI f g =
    (P.map fun x => (f x,g x)).MI Prod.fst Prod.snd := by
  rw [MI_joint,MI_joint]
  rfl

theorem condH_map (f : Ω → Γ) (g : Ω → Δ) : P.condH f g =
    (P.map fun x => (f x,g x)).condH Prod.fst Prod.snd := by
  rw [condH_sub,condH_sub]
  rfl

theorem condH_joint : (P.joint K).condH Prod.fst Prod.snd = P.E (fun x => (K x).H) := by
  rw [condH_sub,entropy,entropy,joint_fst]
  change (P.joint K).H - P.H = _
  rw [joint_H,add_sub_cancel_left]

theorem condH_kernel (f : Ω → Γ) (g : Ω → Δ) {M : Γ → Law Δ}
    (h : (P.map fun x => (f x,g x)) = (P.map f).joint M) :
    P.condH f g = (P.map f).E (fun y => (M y).H) := by
  rw [condH_map,h,condH_joint]

theorem MI_kernel : (P.joint K).MI Prod.fst Prod.snd = (P.bind K).H - P.E (fun x => (K x).H) := by
  rw [MI,condH_joint]
  rfl

theorem mix_entropy (Q : Law Ω) {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) :
    (P.joint K).MI Prod.fst Prod.snd - (Q.joint K).MI Prod.fst Prod.snd ≤
      ((P.support.card:ℝ) + Q.support.card)*τ + 4*(-log τ)*P.tv Q := by
  rw [MI_symm,MI_symm (Q.joint _)]
  simpa only [joint_fst,tv_joint_base] using
    (P.joint K).MI_continuity (Q.joint K) ht hu Prod.snd Prod.fst

theorem condH_bound_on (f : Ω → Γ) (g : Ω → Δ) {b : ℝ}
    (h : ∀ y, 0 < (P.map f).atom y → log ((P.fiber f y).map g).support.card ≤ b) :
    P.condH f g ≤ b :=
  (P.map f).E_le fun y hy => (H_le_log _ (Subset.refl _)).trans (h y hy)

theorem tighten (f : Ω → Γ) (g : Ω → Δ) (s : Ω → Ξ) :
    P.condH (fun x => (f x,g x)) s ≤ P.condH f s := sub_nonneg.mp (P.CMI_nonneg f g s)

theorem map_injective (f : Ω → Γ)
    (hf : ∀ x y, 0 < P.atom x → 0 < P.atom y → f x = f y → x = y) :
    (P.map f).H = P.H :=
  P.entropy_congr f id fun x y hx hy => ⟨hf x y hx hy, fun h => congrArg f h⟩

end ThreeSat.Discrete.Law
