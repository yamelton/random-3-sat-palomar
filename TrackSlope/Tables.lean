module
public import TrackSlope.Lookup
import all TrackSlope.Lookup
public import TrackSlope.Factors
import all TrackSlope.Factors
public import TrackSlope.Catalog
import all TrackSlope.Catalog
@[expose] public section


namespace TrackSlope
open ThreeSat ThreeSat.Enclosure TrackStability TrackPower TrackTint
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def gammaAt (rows : ℕ → ℕ) (i : ℕ) :=
  slice 100 (rows (Nat.div i 2048)) (Nat.mod i 2048)

def gammaCheck (f : ℕ → B) (G : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then Nat.beq (G i) (2^96) else testTop (f i) (G i)

def posCheck (f : ℕ → B) (r : ℕ → ℕ) (j k : ℕ) :=
  let x := packed r j k
  testUp (f x.u) ⟨x.hi,x.err⟩

theorem curve_table {f : ℕ → B} {G : ℕ → ℕ} (e : f = gammaB)
    (h : All (gammaCheck f G) 53249) (j : ℕ) (hj : j ≤ 53248) :
    Linear.val table.curve j = (G j:ℤ) := by
  subst f
  have ht := gamma_eq (k:=j) (g:=G j) (h j (Nat.lt_succ_of_le hj))
  simp only [table,Slope.guide]
  rw [Linear.val,Linear.tab,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact Nat.lt_succ_of_le hj),Array.getElem_ofFn]
  exact ht

theorem values_eq {f : ℕ → B} {r : ℕ → ℕ} (e : f = positive)
    (h : Matrix (posCheck f r) 729 81) : Matrix (checkExp r) 729 81 := by
  subst f
  exact h

theorem checkTransfer {f g : ℕ → ℕ → Bool} {K J : ℕ} (e : f = g)
    (h : Matrix f K J) : Matrix g K J := e ▸ h

namespace Build
open Lean

def gammaData (words sel : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let mut w := #[]
  let mut v := 0
  for i in [0:53249] do
    let g := if i=0 then 2^96 else first (gammaB i)
    v := v + (g <<< (100*(i%2048)))
    if i%2048=2047 || i=53248 then
      w := w.push v
      v := 0
  TrackTint.Build.save words w
  Lookup.numbers sel words w.size
  IO.println s!"Proposed gamma digits in {(← IO.monoMsNow)-t} ms."

end Build
end TrackSlope
