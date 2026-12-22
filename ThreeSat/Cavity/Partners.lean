module
public import ThreeSat.Cavity.Score
import all ThreeSat.Cavity.Score
@[expose] public section


/-!
Choose partners after a deletion. At a fixed public history M is the
posterior of the remaining hidden configuration. The actual density given
the hidden configuration is close to a function of the selected colours.
We may replace their joint posterior by any comparison law.
-/

open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity
variable {Ω I S : Type*} {M : Law Ω} {U : Law I} {K : Ω → Law I}
    {L : I → Ω → S} {ψ : S → ℝ} {B δ : ℝ}

structure Partners (M : Law Ω) (U : Law I) (K : Ω → Law I) (L : I → Ω → S)
    (ψ : S → ℝ) (B δ : ℝ) : Prop where
  bounded : ∀ x, 0 < M.atom x → Cap (K x) U B
  range : ∀ s, ψ s ∈ Set.Icc (0:ℝ) B
  near : ∀ x, 0 < M.atom x → ∀ i, 0 < U.atom i → |ratio (K x) U i - ψ (L i x)| ≤ δ

namespace Partners

theorem cap (h : Partners M U K L ψ B δ) : Cap (M.bind K) U B := by
  intro i
  rw [Law.bind_atom]
  exact M.E_le fun x hx => h.bounded x hx i

theorem density (h : Partners M U K L ψ B δ) (i : I) (hi : 0 < U.atom i) :
    |ratio (M.bind K) U i - (M.map (L i)).E ψ| ≤ δ := by
  rw [ratio,Law.bind_atom,← Law.E_div,Law.E_map,← Law.E_sub]
  exact (M.E_abs _).trans (M.E_le fun x hx => h.near x hx i hi)

theorem product_density (h : Partners M U K L ψ B δ) (hB : 0 ≤ B)
    (D : I → Law S) (i : I) (hi : 0 < U.atom i) :
    |ratio (M.bind K) U i - (D i).E ψ| ≤ δ + 2*B*(M.map (L i)).tv (D i) := by
  have he := (M.map (L i)).bounded_diff (D i) hB ψ (fun s =>
    (abs_of_nonneg (h.range s).1).le.trans (h.range s).2)
  exact (abs_sub_le _ _ _).trans (add_le_add (h.density i hi) he)

theorem product_score (h : Partners M U K L ψ B δ) (hB : 1 ≤ B)
    {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) (D : I → Law S) :
    |(M.bind K).KL U - U.E (fun i => phi ((D i).E ψ))| ≤
      τ + modulus B τ * (δ + 2*B*U.E (fun i => (M.map (L i)).tv (D i))) := by
  have hr (i : I) (_ : 0 < U.atom i) : (D i).E ψ ∈ Set.Icc (0:ℝ) B :=
    ⟨(D i).E_nonneg fun s => (h.range s).1,(D i).E_le fun s _ => (h.range s).2⟩
  refine (h.cap.error hB ht hu hr).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (mod_nn hB ht hu)) _)
  have he := U.E_mono_pos (h.product_density (zero_le_one.trans hB) D)
  simpa only [Law.E_add,Law.E_scale,Law.E_const] using he

/-- After selecting the partners, the posterior of the distinguished
colour is obtained by normalizing the corresponding tilted law. -/
theorem observed (h : Partners M U K L ψ B δ) {A : Type*}
    (f : S → A) (a : A) (i : I) (hi : 0 < U.atom i) :
    |(M.joint K).E (fun z => ind (z.2 = i)*ind (f (L i z.1) = a)) / U.atom i -
      (M.map (L i)).E (fun s => ψ s * ind (f s = a))| ≤ δ := by
  have he (x : Ω) : (K x).E (fun j => ind (j = i)*ind (f (L i x) = a)) =
      (K x).atom i * ind (f (L i x) = a) := Law.E_mul _ _ _
  rw [Law.E_joint]
  simp_rw [he]
  rw [← Law.E_div,Law.E_map,← Law.E_sub]
  apply le_trans (M.E_abs _)
  apply M.E_le
  intro x hx
  rw [← div_mul_eq_mul_div,← sub_mul,abs_mul,abs_of_nonneg (ind_nonneg _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ind_le _)).trans (h.near x hx i hi)

end Partners
end ThreeSat.Cavity
