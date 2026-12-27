module
public import TrackBatch.CertificateWord
public import TrackSlope.Quick
import all TrackSlope.Quick
public import TrackSlope.Roofs
import all TrackSlope.Roofs
public import TrackPower.Dense
import all TrackPower.Dense
@[expose] public section


/-! Precompute a short row of prices for each of the 41 usual roof
values. Other values and longer indices still use the full table.
The auxiliary lookup is proved equal to the original for every key,
roof and index, so the existing window evaluator remains unchanged. -/
namespace TrackSlope.Price
open TrackPower TrackTint
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def choose (b : Bool) (x y : ℕ) := Bool.rec (motive:=fun _ => ℕ) y x b

private theorem choose_eq (b : Bool) (x y : ℕ) : choose b x y = if b then x else y := by
  cases b <;> rfl

noncomputable def direct (eg k : ℕ) := lower 65536 (eg*gamma k/2^176 + 1)

noncomputable def test (e w : ℕ → ℕ) (j k : ℕ) :=
  Nat.beq (Dense.digit 17 (w j) k) (direct (e j) k)

def sizeTest (w : ℕ → ℕ) (j : ℕ) := Dense.fits (17*8192) (w j)

noncomputable def cached (e w : ℕ → ℕ) (key eg k : ℕ) :=
  let j := lower 40 key
  let row := choose (Nat.beq eg (e j)) (w j) 0
  let v := Dense.digit 17 row k
  choose (Nat.beq v 0) (direct eg k) v

private theorem cached_eq {e w : ℕ → ℕ}
    (h : Matrix (test e w) 8192 41) (u : All (sizeTest w) 41) (key eg k : ℕ) :
    cached e w key eg k = direct eg k := by
  let j := lower 40 key
  have hj : j < 41 := by rw [show j = min 40 key from lower_eq _ _];omega
  let v := Dense.digit 17 (choose (Nat.beq eg (e j)) (w j) 0) k
  have hv : v = 0 ∨ v = direct eg k := by
    unfold v
    simp only [choose_eq,Nat.beq_eq]
    split
    · next he =>
        by_cases hk : k < 8192
        · right
          rw [he]
          simpa only [test,Nat.beq_eq] using h j hj k hk
        · left
          have hb : w j < 2^(17*8192) := Dense.fits_iff.mp (u j hj)
          have hu : w j < (2^17)^k := by
            rw [pow_mul] at hb
            exact hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Dense.digit_eq,Nat.div_eq_of_lt hu,Nat.zero_mod]
    · left
      simp [Dense.digit_eq]
  change choose (Nat.beq v 0) (direct eg k) v = _
  simp only [choose_eq,Nat.beq_eq]
  split
  · rfl
  · exact hv.resolve_left (by assumption)

noncomputable def eval (e w : ℕ → ℕ) (key : ℕ)
    (x : Fixed) (y : Roof) (v zp zn : ℕ) (cut : Bool) :=
  let lim := (x.u + anchor - y.g)/2^32
  let i := quickIndex lim v zp zn cut
  quickFinish x (quickExp i) v zp zn i (cached e w key y.hi ((lim-i)/16))

theorem eval_eq {e w : ℕ → ℕ}
    (h : Matrix (test e w) 8192 41) (u : All (sizeTest w) 41) (key : ℕ) :
    eval e w key = quick := by
  funext x y v zp zn cut
  simp only [eval,cached_eq h u,quickExp_eq,quick.correct,evalQuick,quickPrice,direct]

namespace Build
open Lean

def numeral (nm : Name) : CoreM ℕ := do
  let .defnInfo d ← getConstInfo nm | throwError "Expected a constant {nm}."
  -- The roof is a literal. The gamma table uses TrackTint.Build.save,
  -- which splits long words into balanced trees of smaller literals.
  TrackBatch.CertificateWord.read d.value

def data (en wn : Name) : CoreM Unit := do
  let now ← IO.monoMsNow
  let base ← numeral `TrackSlope.roofBase
  let mut gs := #[]
  for i in [0:4] do
    let row ← numeral (.num `TrackSlope.gammaRows i)
    for k in [0:2048] do gs := gs.push (Dense.digit 100 row k)
  for j in [0:41] do
    let eg := (unpackRoof base j).hi
    let mut z := 0
    for k in [0:8192] do
      let p := min 65536 (((eg*gs[k]!) >>> 176)+1)
      z := z + (p <<< (17*k))
    TrackTint.Build.literal (.num en j) eg
    TrackTint.Build.literal (.num wn j) z
  Lookup.numbers en en 41
  Lookup.numbers wn wn 41
  IO.println s!"Proposed 41 × 8192 prices in {(← IO.monoMsNow)-now} ms."

end Build
#print axioms eval_eq
end TrackSlope.Price
