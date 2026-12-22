module
public import TrackTint.Blocks
import all TrackTint.Blocks
public import TrackPower.Ball
import all TrackPower.Ball
public import SatPhase
import all SatPhase
@[expose] public section


/-!
Precompute the upper endpoints in Phase.toll. Each candidate table
is just a natural-number literal. Rechecking the original endpoints
uses exact arithmetic and the kernel conversions in TrackTint.Build.
-/
namespace TrackTint
set_option maxRecDepth 8192
open ThreeSat ThreeSat.Enclosure TrackPower TrackStability

def encodePos (v : Box) : B := ⟨.pos v.mid.toNat,v.err.toNat⟩
def pi := encodePos Weights.piBox
def rate := encodePos Phase.rateBox

theorem encodePos_eq (x : Box) (h : 0 ≤ x.mid) (e : 0 ≤ x.err) :
    (encodePos x).val = x := by
  simp only [encodePos,B.val,Z.val_pos,Int.toNat_of_nonneg h,Int.toNat_of_nonneg e]

@[simp] theorem pi_eq : pi.val = Weights.piBox :=
  encodePos_eq _ (by decide +kernel) (by decide +kernel)
@[simp] theorem rate_eq : rate.val = Phase.rateBox :=
  encodePos_eq _ (by decide +kernel) (by decide +kernel)

def toll (N k : ℕ) :=
  ((pi.mul (B.rat (.pos k) (4*N))).evalExp).div (10^11)

theorem val_toll (N k : ℕ) : (toll N k).val = Phase.toll N k := by
  simp only [toll,Phase.toll,B.val_div,B.val_evalExp,B.val_mul,pi_eq,
    B.val_rat,Z.val_pos,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]

def width := 300
def part (t k : ℕ) := slice width t k

def validToll (N t k : ℕ) :=
  let v := toll N k
  Nat.beq (v.c.p+v.e) (part t k+v.c.n)

theorem part_eq {N t K : ℕ} (h : All (validToll N t) K) {k : ℕ} (hk : k < K) :
    (part t k : ℤ) = (Phase.toll N k).hi := by
  have he := h k hk
  simp only [validToll,Nat.beq_eq] at he
  rw [← val_toll,Box.hi,B.val]
  simp only [Z.val]
  omega

namespace Build
open Lean

def packTolls (N K : Nat) : Nat := Id.run do
  let mut z := 0
  for k in [0:K] do
    let v := toll N k
    z := z + ((v.c.p + v.e - v.c.n) <<< (width*k))
  return z

def runTolls (N K : Nat) (nm pr : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  literal nm (packTolls N K)
  let f := mkApp2 (mkConst ``TrackTint.validToll) (mkRawNatLit N) (mkConst nm)
  prove pr f K 12
  IO.println s!"Checked {K} tolls at N = {N} in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats."

end Build
end TrackTint
