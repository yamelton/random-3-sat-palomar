module
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Iterate
public import TrackPanels.Profile
import all TrackPanels.Profile
public import Init.Data.String.Lemmas.Iterate
@[expose] public section

namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox PanelChecks

/- The default String iterator uses extrinsic recursion. Use the equivalent
list iteration to let the kernel evaluate the printed rational endpoints. -/
def digitsOK (s : String) : Bool := Id.run do
  let mut lastWasDigit := false

  for c in s.toList do
    if c = '_' then
      if !lastWasDigit then
        return false
      lastWasDigit := false
    else if c.isDigit then
      lastWasDigit := true
    else
      return false

  return lastWasDigit

def readNat (s : String) : Option Nat :=
  if digitsOK s then
    some <| s.toList.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) 0
  else
    none

theorem readNat_eq (s : String) : readNat s = s.toNat? := by
  simp only [readNat, digitsOK, String.toNat?, String.Slice.toNat?, String.Slice.isNat,
    String.Slice.forIn_eq_forIn_toList, String.Slice.foldl_eq_foldl_toList, String.copy_toSlice] <;> rfl

def readFraction (s : String) : Option (Nat × Nat) := do
  match s.splitOn "/" with
  | [n,d] => return (← readNat n, ← readNat d)
  | [n] => return (← readNat n, 1)
  | _ => none
theorem readFraction_eq (s : String) : readFraction s = PanelChecks.fraction s := by
  simp only [readFraction, PanelChecks.fraction, readNat_eq] <;> rfl

def readHead (p : Panel) (k D a b den : ℕ) :=
  decide (p.k=k) && decide (p.lower.size=64) && decide (p.upper.size=64) &&
  decide (2*p.upper[0]!≤D) &&
  PanelChecks.sameFraction (readFraction p.left) a den &&
  PanelChecks.sameFraction (readFraction p.right) b den

def readChecks (k i : ℕ) : Bool :=
  let p := row k i
  readHead p k D (num k i) (num k i+step k) (dens k) &&
    rowEnd k p #[outside p 0] && (List.range 64).all (rowOK p D) &&
    decide (0≤(toGrid (scale (endpoints (endpoint k i) (endpoint k (i+1))) k)).lo)
theorem readChecks_eq (k i : ℕ) : readChecks k i = checks k i := by
  simp only [readChecks,checks,readHead,rowHead,readFraction_eq]

end TrackPanels
