module
public import ThreeSat.Law.Entropy
import all ThreeSat.Law.Entropy
@[expose] public section


/-! Ordered independent samples and relative entropy to the product of marginals. -/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete

namespace Law
variable {Ω Γ ι : Type*}

def sequence (Q : ι → Law Γ) : List ι → Law (List Γ)
  | [] => pure []
  | i::us => (Q i).bind fun y => (sequence Q us).map (List.cons y)

def draws (P : Law Ω) : ℕ → Law (List Ω)
  | 0 => pure []
  | t+1 => P.bind fun x => (draws P t).map (List.cons x)

theorem draws_append (P : Law Ω) (m n : ℕ) (f : List Ω → ℝ) :
    (P.draws (m+n)).E f = (P.draws m).E fun xs =>
      (P.draws n).E fun ys => f (xs ++ ys) := by
  induction m generalizing f with
  | zero => simp [draws]
  | succ m ih =>
    rw [Nat.succ_add,draws,draws]
    simp only [E_bind,E_map,ih,List.cons_append]

theorem draws_succ (P : Law Ω) (m : ℕ) (f : List Ω → ℝ) :
    (P.draws (m+1)).E f = (P.draws m).E fun xs => P.E fun y => f (xs ++ [y]) := by
  rw [P.draws_append m 1]
  rfl

theorem draws_length (P : Law Ω) (m : ℕ) :
    ∀ xs, 0 < (P.draws m).atom xs → xs.length = m := by
  induction m with
  | zero =>
    intro xs hx
    by_cases h : [] = xs
    · simp [← h]
    · simp [draws,atom,mass,h] at hx
  | succ m ih =>
    intro xs hx
    by_contra hn
    have hu : (P.draws (m+1)).atom xs ≤ 0 := by
      rw [draws,bind_atom]
      apply E_le
      intro i _
      apply (P.draws m).E_le (f := fun a => ind (i::a = xs))
      intro ys hy
      exact (ind_false (by rintro rfl; simp [ih _ hy] at hn)).le
    exact hx.not_ge hu

theorem seq_atom (Q : ι → Law Γ) (i : ι) (us : List ι) (y : Γ) (ys : List Γ) :
    (sequence Q (i::us)).atom (y::ys) = (Q i).atom y * (sequence Q us).atom ys := by
  unfold atom mass
  simp only [sequence,E_bind,E_map,List.cons.injEq,ind_and,E_scale,E_mul]

end Law

namespace Pin
variable {Ω Γ ι K : Type*}

/-- Read the entries of a configuration in a prescribed order. -/
def read (X : ι → Ω → K) (us : List ι) (x : Ω) : List K := us.map fun i => X i x

variable (P : Law Ω) (X : ι → Ω → K)

def actual (us : List ι) := P.map (read X us)
def independent (us : List ι) := Law.sequence (fun i => P.map (X i)) us

def singles : List ι → ℝ
  | [] => 0
  | i::us => P.entropy (X i) + singles us

theorem product_pos (us : List ι) (x : Ω) (hx : 0 < P.atom x) :
    0 < (independent P X us).atom (read X us x) := by
  induction us with
  | nil => simp [independent,Law.sequence,Law.atom,Law.mass,read]
  | cons i us ih =>
    change 0 < (independent P X (i::us)).atom (X i x :: read X us x)
    unfold independent at *
    rw [Law.seq_atom]
    exact mul_pos (hx.trans_le (P.atom_le_map _ _)) ih

theorem dominated (us : List ι) :
    (actual P X us).AC (independent P X us) := by
  intro ys hy
  obtain ⟨x,hx,rfl⟩ := (P.atom_map_pos (read X us) ys).mp hy
  exact product_pos P X us x hx

theorem cross (us : List ι) :
    P.E (fun x => -log ((independent P X us).atom (read X us x))) = singles P X us := by
  induction us with
  | nil => simp [independent,Law.sequence,Law.atom,Law.mass,read,singles]
  | cons i us ih =>
    rw [singles,← ih,Law.entropy_eq,← Law.E_add]
    apply P.E_congr_pos
    intro x hx
    change -log ((independent P X (i::us)).atom (X i x :: read X us x)) = _
    have h := product_pos P X us x hx
    unfold independent at h ⊢
    rw [Law.seq_atom,Real.log_mul (hx.trans_le (P.atom_le_map (X i) x)).ne'
      h.ne',neg_add]

def discrepancy (us : List ι) := (actual P X us).KL (independent P X us)

theorem discrepancy_eq (us : List ι) :
    discrepancy P X us = singles P X us - P.entropy (read X us) := by
  rw [discrepancy,Law.KL_eq _ _ (dominated _ _ _),← cross P X us]
  rfl

theorem discrepancy_nn (us : List ι) : 0 ≤ discrepancy P X us :=
  Law.KL_nn _ _ (dominated P X us)

end Pin
end ThreeSat.Discrete
