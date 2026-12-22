module
public import BypassLow.Next.Combined
import all BypassLow.Next.Combined
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
@[expose] public section


/-! Match the 498 nodes in order, lift every natural subtotal to its integer
specification, and prove the nine budget inequalities by kernel reduction. -/
namespace BypassNext.Prices
open ThreeSat.Profile (unitCost)
open ThreeSat.Reference (den coarse)
open TrackBatch.Prices (lift allRows denom)
open BypassNext.Profile

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem toCoarse : lift allRows = coarse := by decide +kernel

private theorem rowBound : ∀ a ∈ allRows, a.1 ≤ denom := by
  have h : allRows.all (fun a => decide (a.1 ≤ denom)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem amount_eq (j : Nat) (hj : j < 9) :
    totalPrice den coarse j = amounts j := by
  have hd : den = (denom : Int) := by decide +kernel
  rw [← toCoarse, hd, ← lift_both _ _ _ (by decide) rowBound, calculated j hj]

private theorem budget_ok :
    (List.range 9).all (fun j => decide
      (100*(amounts j : Int) ≤ budget j * (480*unitCost*((coarse.map Prod.snd).sum)^2))) = true := by
  decide +kernel

theorem verify_prices : verify den coarse = true := by
  apply List.all_eq_true.mpr
  intro j hj
  rw [amount_eq j (List.mem_range.mp hj)]
  exact List.all_eq_true.mp budget_ok j hj

#print axioms verify_prices
end BypassNext.Prices
