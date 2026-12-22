module
public import TrackBatch.Lanes
import all TrackBatch.Lanes
public import TrackBatch.Index
import all TrackBatch.Index
public import TrackPower.Dense
import all TrackPower.Dense
@[expose] public section


/-! The 32-bit prices can be bounded independently of their evaluation.
A 17-bit mask checks the digits of a row and of that row after adding
65535 in each lane. The first check rules out every carry in the addition. -/
namespace TrackStairBound
open TrackPower TrackBatch TrackBatch.Radix TrackBatch.Lanes

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def rowTest (n z : Nat) :=
  let v := Nat.add z (tiles 32 n 65535)
  Nat.beq (pick 32 n 0 17 z) z && Nat.beq (pick 32 n 0 17 v) v

private theorem fields {f : Nat → Nat} {n : Nat}
    (hf : ∀ i < n, f i < base 32)
    (h : pick 32 n 0 17 (forward 32 n f) = forward 32 n f) :
    ∀ j < n, f j ≤ 131071 := by
  intro j hj
  rw [pick_eq (by decide) hf] at h
  have he := congrArg (fun v => Lanes.lane 32 v j) h
  dsimp only at he
  have hs (i : Nat) (_ : i < n) : (f i >>> 0) &&& (2^17-1) < base 32 :=
    lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [lane_forward hs j hj,lane_forward hf j hj] at he
  exact he.symm.le.trans Nat.and_le_right

theorem row_ok {n z : Nat} (h : rowTest n z = true) :
    ∀ j < n, Dense.digit 32 z j ≤ 65536 := by
  simp only [rowTest,Bool.and_eq_true,Nat.beq_eq] at h
  have hu : tiles 32 n (2^17-1) < base 32 ^ n := by
    rw [tiles_eq]
    exact forward_lt fun i _ => by decide
  have hz : z < base 32 ^ n := by
    rw [← h.1]
    exact lt_of_le_of_lt Nat.and_le_right hu
  have he := rebuild hz
  have hl (i : Nat) (_ : i < n) := lane_lt 32 z i
  have h₁ := fields hl (by rw [← he]; exact h.1)
  let f := fun j => Lanes.lane 32 z j + 65535
  have hf (i : Nat) (hi : i < n) : f i < base 32 := by
    have := h₁ i hi
    change Lanes.lane 32 z i + 65535 < 4294967296
    omega
  have hv : Nat.add z (tiles 32 n 65535) = forward 32 n f := by
    change z + tiles 32 n 65535 = _
    conv_lhs => lhs;rw [he]
    rw [tiles_eq,Lanes.add]
  have h₂ := fields hf (by rw [← hv]; exact h.2)
  intro j hj
  have hh : Lanes.lane 32 z j + 65535 ≤ 131071 := h₂ j hj
  change Lanes.lane 32 z j ≤ 65536
  omega

def Valid (q : Nat → Nat) (s n : Nat) :=
  ∀ i < n, ∀ j < s, Dense.digit 32 (q i) j ≤ 65536

def check (q : Nat → Nat) (s start n : Nat) :=
  Nat.rec (motive:=fun _ => Bool) true
    (fun j b => b && rowTest s (q (Nat.add start j))) n

theorem checked (q : Nat → Nat) (s start n : Nat) (h : check q s start n = true) :
    ∀ i < n, rowTest s (q (start+i)) = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change (check q s start n && rowTest s (q (start+n))) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact ih h.1 i hi
    · exact h.2

theorem empty (q : Nat → Nat) (s : Nat) : Valid q s 0 := by
  intro i hi
  omega

theorem append (q : Nat → Nat) (s start n : Nat)
    (h : Valid q s start) (k : check q s start n = true) : Valid q s (start+n) := by
  intro i hi
  by_cases hu : i < start
  · exact h i hu
  have hh := checked q s start n k (i-start) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at hh
  exact row_ok hh

namespace Build
open Lean TrackBatch.Index.Build

def window (tag : String) := Name.str `TrackStairBound ("W"++tag)
def prices (tag : String) := Name.str `TrackPower ("W"++tag) ++ `prices

def generate (tag : String) (r s : Nat) (size := 64) : CoreM Unit := do
  let t ← IO.monoMsNow
  if size == 0 then throwError "empty price block"
  let goal := window tag ++ `boundedData
  let q := mkConst (prices tag)
  let spec := mkApp2 (mkConst ``Valid) q (nat s)
  let mut pr := mkApp2 (mkConst ``empty) q (nat s)
  for k in [0:(r+size-1)/size] do
    let i := k*size
    let n := min size (r-i)
    let lemmaName := Name.num goal i
    let p := mkApp6 (mkConst ``TrackStairBound.append) q (nat s) (nat i) (nat n) pr trueRefl
    prove lemmaName (mkApp spec (nat (i+n))) p
    pr := mkConst lemmaName
  prove goal (mkApp spec (nat r)) pr
  IO.println s!"price bounds {tag}: {r} × {s} in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end Build

#print axioms TrackStairBound.append
end TrackStairBound
