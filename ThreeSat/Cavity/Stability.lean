module
public import ThreeSat.Cavity.Posterior
import all ThreeSat.Cavity.Posterior
public import ThreeSat.Law.Decorrelate
import all ThreeSat.Law.Decorrelate
@[expose] public section


/-!
Posteriors at additional sockets are stable under an insertion. The
right side is controlled by a pinning estimate with one more query.
-/

open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity

variable {Ω Γ I S : Type*}

theorem tilt_prod (D : Law S) (A : Law Γ) (ψ : S → ℝ) (h : ∀ s, 0 ≤ ψ s) :
    (tilt (D.prod A) (ψ ∘ Prod.fst)).map Prod.snd = A := by
  let f : S × Γ → ℝ := ψ ∘ Prod.fst
  have he : (D.prod A).E f = D.E ψ := by simp [f]
  rcases (D.E_nonneg h).eq_or_lt with hz|hz
  · have hn : ¬((∀ s, 0 ≤ f s) ∧ 0 < (D.prod A).E f) := by rw [he,← hz]; simp
    rw [tilt,dif_neg hn,Law.prod_snd]
  · ext g
    apply mul_left_cancel₀ hz.ne'
    change D.E ψ * (tilt _ f).E (fun z => g z.2) = _
    rw [← he,tilt_eq (D.prod A) (ψ := f) (fun z => h z.1)]
    simp [f]

variable {M : Law Ω} {U : Law I} {K : Ω → Law I}
    {L : I → Ω → S} {ψ : S → ℝ} {B δ : ℝ}

theorem Partners.further (h : Partners M U K L ψ B δ) (Z : I → Ω → Γ) :
    Partners M U K (fun i x => (L i x,Z i x)) (ψ ∘ Prod.fst) B δ :=
  ⟨h.bounded,fun _ => h.range _,h.near⟩

theorem Partners.stable (h : Partners M U K L ψ B δ) (hB : 0 ≤ B)
    (D : I → Law S) (Z : I → Ω → Γ) :
    (M.bind K).E (fun i => ((after M K i).map (Z i)).tv (M.map (Z i))) ≤
      2*(δ + 2*B*U.E (fun i =>
        (M.map (fun x => (L i x,Z i x))).tv ((D i).prod (M.map (Z i))))) := by
  refine le_trans ?_ ((h.further Z).posterior hB (fun i => (D i).prod (M.map (Z i))))
  apply Law.E_mono
  intro i
  have he := ((after M K i).map (fun x => (L i x,Z i x))).tv_map
    (tilt ((D i).prod (M.map (Z i))) (ψ ∘ Prod.fst)) Prod.snd
  rw [tilt_prod _ _ ψ (fun s => (h.range s).1)] at he
  exact he

theorem Partners.predict (h : Partners M U K L ψ B δ) (hB : 0 ≤ B)
    (D : I → Law S) (f : I → S → Γ) :
    (M.bind K).E (fun i => ((after M K i).map (f i ∘ L i)).tv ((tilt (D i) ψ).map (f i))) ≤
      2*(δ + 2*B*U.E (fun i => (M.map (L i)).tv (D i))) :=
  le_trans ((M.bind K).E_mono fun i =>
    ((after M K i).map (L i)).tv_map (tilt (D i) ψ) (f i)) (h.posterior hB D)

end ThreeSat.Cavity
