module
public import ThreeSat.Cavity.Partners
import all ThreeSat.Cavity.Partners
@[expose] public section


open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity

variable {Ω Γ I S : Type*}

def tilt (M : Law S) (ψ : S → ℝ) :=
  if h : (∀ s, 0 ≤ ψ s) ∧ 0 < M.E ψ then M.restrict ψ h.1 h.2 else M

theorem tilt_eq (M : Law S) {ψ : S → ℝ} (h : ∀ s, 0 ≤ ψ s) (f : S → ℝ) :
    M.E ψ * (tilt M ψ).E f = M.E fun s => ψ s * f s := by
  rcases (M.E_nonneg h).eq_or_lt with he|he
  · rw [← he,zero_mul,← M.E_const 0]
    apply M.E_congr_pos
    intro x hx
    have hu : M.atom x * ψ x ≤ M.E ψ := by
      rw [M.E_eq]
      exact single_le_sum (f := fun y => M.atom y*ψ y)
        (fun y _ => mul_nonneg (M.atom_nn y) (h y)) ((M.mem x).mpr hx)
    have h₀ : ψ x = 0 := (h x).eq_or_lt.resolve_right
      (fun hh => (mul_pos hx hh).not_ge (hu.trans he.ge)) |>.symm
    rw [h₀,zero_mul]
  · rw [tilt,dif_pos (And.intro h he)]
    exact mul_div_cancel₀ _ he.ne'

def after (M : Law Ω) (K : Ω → Law I) (i : I) :=
  ((M.joint K).fiber Prod.snd i).map Prod.fst

theorem after_eq (M : Law Ω) (K : Ω → Law I) (i : I) (f : Ω → ℝ) :
    (M.bind K).atom i * (after M K i).E f =
      M.E (fun x => (K x).atom i * f x) := by
  have he := (M.joint K).mass_E_given (fun z => z.2 = i) (fun z => f z.1)
  simp only [Law.E_joint,Law.E_mul] at he
  exact he

variable {M : Law Ω} {U : Law I} {K : Ω → Law I}
    {L : I → Ω → S} {ψ : S → ℝ} {B δ : ℝ}

theorem Partners.weighted (h : Partners M U K L ψ B δ) (i : I) (hi : 0 < U.atom i)
    {f : S → ℝ} (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1) :
    |ratio (M.bind K) U i * ((after M K i).map (L i)).E f -
      (M.map (L i)).E (fun s => ψ s * f s)| ≤ δ := by
  rw [ratio,Law.E_map,div_mul_eq_mul_div,after_eq,← Law.E_div,Law.E_map,← Law.E_sub]
  refine (M.E_abs _).trans (M.E_le ?_)
  intro x hx
  rw [← div_mul_eq_mul_div,← sub_mul,abs_mul,abs_of_nonneg (hf _).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _).2).trans (h.near x hx i hi)

theorem Partners.posterior_point (h : Partners M U K L ψ B δ) (hB : 0 ≤ B)
    (D : I → Law S) (i : I) (hi : 0 < U.atom i) :
    ratio (M.bind K) U i * ((after M K i).map (L i)).tv (tilt (D i) ψ) ≤
      2*(δ + 2*B*(M.map (L i)).tv (D i)) := by
  let A := (after M K i).map (L i)
  let C := tilt (D i) ψ
  let f := A.chooseTest C
  have hf (s : S) : f s ∈ Set.Icc (0:ℝ) 1 := A.test_range C s
  have he := h.weighted i hi hf
  have hu := (M.map (L i)).bounded_diff (D i) hB (fun s => ψ s*f s)
    (fun s => by rw [abs_of_nonneg (mul_nonneg (h.range s).1 (hf s).1)]
                 exact (mul_le_of_le_one_right (h.range s).1 (hf s).2).trans (h.range s).2)
  rw [← tilt_eq (D i) (fun s => (h.range s).1)] at hu
  have hd := h.product_density hB D i hi
  have hv : C.E f ∈ Set.Icc (0:ℝ) 1 := ⟨C.E_nonneg fun s => (hf s).1,
    C.E_le fun s _ => (hf s).2⟩
  have hn := mul_le_mul_of_nonneg_right (abs_le.mp hd).1 hv.1
  have hp := mul_le_of_le_one_right ((abs_nonneg _).trans hd) hv.2
  change ratio (M.bind K) U i * (A.E f-C.E f) ≤ _
  change |ratio (M.bind K) U i * A.E f - _| ≤ δ at he
  change |_ - (D i).E ψ * C.E f| ≤ _ at hu
  linarith only [hn,hp,(abs_le.mp he).2,(abs_le.mp hu).2]

theorem Partners.posterior (h : Partners M U K L ψ B δ) (hB : 0 ≤ B) (D : I → Law S) :
    (M.bind K).E (fun i => ((after M K i).map (L i)).tv (tilt (D i) ψ)) ≤
      2*(δ + 2*B*U.E (fun i => (M.map (L i)).tv (D i))) := by
  have he := U.E_mono_pos (h.posterior_point hB D)
  simp only [Law.E_scale,Law.E_const,Law.E_add] at he
  refine le_trans (le_of_eq ?_) he
  have hs : (M.bind K).support ⊆ U.support := by simpa [Finset.subset_iff] using! h.cap.ac
  rw [Law.E_eq_on _ _ hs,U.E_eq]
  apply sum_congr rfl
  intro i hi
  rw [ratio,← mul_assoc,mul_div_cancel₀ _ ((U.mem i).mp hi).ne']

end ThreeSat.Cavity
