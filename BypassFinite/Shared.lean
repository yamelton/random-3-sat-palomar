module
public import BypassLow.Next.Form
import all BypassLow.Next.Form
@[expose] public section


/-! Statement needed for the balanced part of the extrapolated mixture. -/
open MeasureTheory ThreeSat ThreeSat.Stability ThreeSat.Polarized ThreeSat.Tree
noncomputable section

namespace BypassFinite

def sharedTest (j : ℕ) (p : Pair) : ℝ :=
  BypassNext.target (U (balance p)) (W (balance p)) j

def sharedPair : ℕ → ℕ × ℕ
  | 0 => (100,1260)
  | 1 => (59,630)
  | 2 => (40,325)
  | 3 => (27,175)
  | _ => (16,100)

def sharedLimit (j : ℕ) : ℝ :=
  (sharedPair j).1 + (sharedPair j).2 * (3079/10000 : ℝ)^2

def SharedClaim : Prop :=
  ∀ (P : Process) [P.data.Bounds] (j : ℕ), j ≤ 8 →
    (∫ p, sharedTest j p ∂P.data.law) ≤ sharedLimit j

end BypassFinite
