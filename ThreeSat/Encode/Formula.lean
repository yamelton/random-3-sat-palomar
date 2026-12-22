module
public import ThreeSat.Encode.Plans
import all ThreeSat.Encode.Plans
public import ThreeSat.Formula
import all ThreeSat.Formula
@[expose] public section


/-! The string of literals and the formula contain the same information. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

open OAI.DilutedSpinGlass

variable {n m : ℕ}

def toFormula : Text n m ≃ Instance n m where
  toFun f c := (fun j => (f (c,j)).1,fun j => (f (c,j)).2)
  invFun F q := ((F q.1).1 q.2,(F q.1).2 q.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem KL_eq_card {Ω : Type} [Fintype Ω] [Nonempty Ω] (U : Law Ω) :
    KL U.asFinite FiniteLaw.uniform = log (Fintype.card Ω) - U.H := by
  rw [KL,Law.asFinite_E,Law.H]
  conv_rhs => lhs; rw [← U.E_const (log (Fintype.card Ω))]
  rw [← Law.E_sub]
  apply Law.E_congr_pos
  intro x hx
  change log (U.atom x / (Fintype.card Ω : ℝ)⁻¹) = _
  rw [div_inv_eq_mul,log_mul hx.ne' (by positivity)]
  ring

theorem KL_text [NeZero n] (U : Law (Text n m)) :
    KL (U.map toFormula).asFinite FiniteLaw.uniform =
      Fintype.card (Place m) * log (n * 2 : ℝ) - U.H := by
  rw [KL_eq_card,U.map_injective toFormula (fun _ _ _ _ h => toFormula.injective h),
    ← Fintype.card_congr (toFormula (n := n) (m := m))]
  simp only [Text,Fintype.card_fun,Lit,Fintype.card_prod (Fin n) Bool,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]

end ThreeSat.Encode
