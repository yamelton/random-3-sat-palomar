module
public import ThreeSat.Law.Tensor
import all ThreeSat.Law.Tensor
public import ThreeSat.Law.Pairs
import all ThreeSat.Law.Pairs
@[expose] public section


/-! Side information at a sparse set of sites. The bounds on support size
and entropy apply even when the locations depend on the complete record. -/
open Filter Finset ThreeSat.Discrete Real
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {A J Ω : Type} [Fintype A] [Nonempty A] [Fintype J]

def blank (u : ℝ) := -log (1-u)
def written (u : ℝ) (A : Type) [Fintype A] := -log (u / Fintype.card A)

variable {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1)

include hu in
theorem blank_nn : 0 ≤ blank u :=
  neg_nonneg.mpr (log_nonpos (sub_pos.mpr hu.2).le (sub_le_self _ hu.1.le))

include hu in
theorem written_nn (A : Type) [Fintype A] [Nonempty A] : 0 ≤ written u A := by
  apply neg_nonneg.mpr
  have hc : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  exact log_nonpos (div_nonneg hu.1.le (by positivity)) (by
    rw [div_le_one (by positivity)]; exact hu.2.le.trans hc)

def wordProb (u : ℝ) : Option A → ℝ
  | none => 1-u
  | some _ => u / Fintype.card A

include hu in
theorem wordPos (x : Option A) : 0 < wordProb u x := by
  cases x
  · exact sub_pos.mpr hu.2
  · exact div_pos hu.1 (by positivity)

def wordLaw : Law (Option A) :=
  Law.weighted univ (wordProb u) (fun x => (wordPos hu x).le) (by
    simp only [Fintype.sum_option,wordProb,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by positivity),sub_add_cancel])

theorem wordAtom (x : Option A) : (wordLaw hu).atom x = wordProb u x := by
  change (∑ y : Option A, wordProb u y * ind (y = x)) = _
  simp [ind]

def marked (y : J → Option A) := univ.filter (fun j => y j ≠ none)

include hu in
theorem sparse (P : Law Ω) (f : Ω → J → Option A) (w : ℕ)
    (h : ∀ x, 0 < P.atom x → (marked (f x)).card ≤ w) :
    P.entropy f ≤ Fintype.card J * blank u + w * written u A := by
  let Q : Law (J → Option A) := Law.tensor (fun _ => wordLaw hu)
  have he (y : J → Option A) : Q.atom y = ∏ j, wordProb u (y j) := by
    simp only [Q,Law.tensor_atom,wordAtom]
  have ha : (P.map f).AC Q := by
    intro y _
    rw [he]
    exact prod_pos fun _ _ => wordPos hu _
  have hn := (P.map f).KL_nn Q ha
  rw [Law.KL_eq _ _ ha,Law.E_map] at hn
  refine (le_of_sub_nonneg hn).trans (P.E_le fun x hx => ?_)
  dsimp only
  rw [he,log_prod _ _ (fun j _ => (wordPos hu _).ne'),← sum_neg_distrib]
  calc
    _ ≤ ∑ j, (blank u + (if f x j ≠ none then 1 else 0)*written u A) := by
      apply sum_le_sum
      intro j _
      cases h' : f x j with
      | none => simp [wordProb,blank]
      | some a => simpa [wordProb,written] using blank_nn hu
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,sum_boole,sum_const,card_univ,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h x hx) (written_nn hu _))

theorem pair_le {B C : Type} (P : Law Ω) (f : Ω → B) (g : Ω → C) :
    P.entropy (fun x => (f x,g x)) ≤ P.entropy f + P.entropy g := by
  rw [P.chain f g]
  exact add_le_add le_rfl (P.condH_le f g)

end ThreeSat.Encode
