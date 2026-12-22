module
public import ThreeSat.Cavity.Likelihood
import all ThreeSat.Cavity.Likelihood
@[expose] public section


open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity
variable {Ω Γ G I : Type*}

def average (P : Law G) (K U : G → Law I) := P.E (fun y => (K y).KL (U y))
def Capped (P : Law G) (K U : G → Law I) (B : ℝ) :=
  ∀ y, 0 < P.atom y → Cap (K y) (U y) B

variable {P Q : Law G} {K L U : G → Law I} {B τ : ℝ}

theorem Capped.bound (h : Capped P K U B) :
    average P K U ∈ Set.Icc (0:ℝ) (log B) :=
  ⟨P.E_ge fun y hy => Law.KL_nn _ _ (h y hy).ac,
    P.E_le fun y hy => KL_upper (h y hy)⟩

theorem Capped.compare (h : Capped P K U B)
    (h' : ∀ y, 0 < Q.atom y → (L y).AC (U y))
    (ht : 0 < τ) (hu : τ ≤ 1) (hB : 1 ≤ B) :
    average P K U - average Q L U ≤
      τ + 2*(log B-log τ)*(P.joint K).tv (Q.joint L) := by
  let f : G × I → ℝ := fun z =>
    if 0 < P.atom z.1 then clip (K z.1) (U z.1) τ z.2 else 0
  have hp : average P K U ≤ (P.joint K).E f := by
    rw [Law.E_joint]
    apply P.E_mono_pos
    intro y hy
    simpa only [f,if_pos hy] using clip_self (h y hy).ac τ
  have hq : (Q.joint L).E f ≤ average Q L U + τ := by
    rw [Law.E_joint,← Q.E_const τ,average,← Law.E_add]
    apply Q.E_mono_pos
    intro y hy
    by_cases h₀ : 0 < P.atom y
    · simpa only [f,if_pos h₀] using clip_comparison (h' y hy) ht (K y)
    · simp only [f,if_neg h₀,Law.E_const]
      exact add_nonneg (Law.KL_nn _ _ (h' y hy)) ht.le
  have hs := sub_nonneg.mpr (le_trans (log_nonpos ht.le hu) (log_nonneg hB))
  have hd := (P.joint K).bounded_diff (Q.joint L) hs f (by
    rintro ⟨y,i⟩
    by_cases hy : 0 < P.atom y
    · simpa only [f,if_pos hy] using clip_bound ht hu hB (h y hy) i
    · simp only [f,if_neg hy,abs_zero]; exact hs)
  linarith only [hp,hq,(abs_le.mp hd).2]

theorem Capped.continuity (h : Capped P K U B) (h' : Capped Q L U B)
    (ht : 0 < τ) (hu : τ ≤ 1) (hB : 1 ≤ B) :
    |average P K U - average Q L U| ≤
      τ + 2*(log B-log τ)*(P.joint K).tv (Q.joint L) := by
  apply abs_le.mpr
  refine ⟨?_,h.compare (fun y hy => (h' y hy).ac) ht hu hB⟩
  rw [neg_le,neg_sub,Law.tv_comm]
  exact h'.compare (fun y hy => (h y hy).ac) ht hu hB

def posterior (M : Law Ω) (g : Ω → G) (i : Ω → I) (y : G) := (M.fiber g y).map i

theorem join_post (M : Law Ω) (g : Ω → G) (i : Ω → I) :
    (M.map g).joint (posterior M g i) = M.map (fun x => (g x,i x)) := by
  apply Law.atom_ext
  rintro ⟨y,z⟩
  rw [Law.joint_atom]
  exact M.fiber_map g i y z

theorem charge_continuity {M : Law Ω} {N : Law Γ}
    {g : Ω → G} {j : Γ → G} {i : Ω → I} {k : Γ → I}
    (h : Capped (M.map g) (posterior M g i) U B)
    (h' : Capped (N.map j) (posterior N j k) U B)
    (ht : 0 < τ) (hu : τ ≤ 1) (hB : 1 ≤ B) :
    |charge M g i U - charge N j k U| ≤
      τ + 2*(log B-log τ)*(M.map fun x => (g x,i x)).tv (N.map fun x => (j x,k x)) := by
  have hh := h.continuity h' ht hu hB
  rw [join_post,join_post] at hh
  exact hh

end ThreeSat.Cavity
