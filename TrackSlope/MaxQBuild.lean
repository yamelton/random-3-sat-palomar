module
public import TrackSlope.MaxQ
import all TrackSlope.MaxQ
@[expose] public section


/-! Check the packed maximum by consecutive blocks of rows. The kernel
can discard intermediate large numerals at the end of each block. -/
namespace TrackSlope.MaxQ
open ThreeSat TrackPower
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def advance (q : ℕ → ℕ) (s start n seed : ℕ) :=
  let mask := full s
  let marked := sent s
  Nat.rec (motive:=fun _ => ℕ) seed
    (fun i a => merge marked a (Nat.land (q (Nat.add start i)) mask)) n

theorem initial (q : ℕ → ℕ) (s : ℕ) : reduce q 0 s = 0 := rfl

theorem advance_eq (q : ℕ → ℕ) (s start n : ℕ) :
    reduce q (start+n) s = advance q s start n (reduce q start s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pair s (reduce q (start+n) s) (q (start+n)) =
      pair s (advance q s start n (reduce q start s)) (q (start+n))
    rw [ih]

theorem append (q : ℕ → ℕ) (s start n prev next : ℕ) (h : reduce q start s = prev)
    (e : advance q s start n prev = next) : reduce q (start+n) s = next := by
  rw [advance_eq,h,e]

theorem values (T : Array Linear.Big) (q : ℕ → ℕ) (r s z : ℕ)
    (h : Prices T q r s) (e : reduce q r s = z) (j : ℕ) :
    Linear.val (Cascade.maxQ T r s) j = (Dense.digit 32 z j:ℤ) := by
  rw [← e,maxQ_eq h]

theorem bounds (T : Array Linear.Big) (q : ℕ → ℕ) (r s z : ℕ)
    (h : Prices T q r s) (e : reduce q r s = z) (j : ℕ) :
    Dense.digit 32 z j ≤ 65536 := by
  rw [← e]
  exact bound h j

open Lean

def declaration (nm : Name) (body : Expr) : CoreM Unit := do
  let ty ← Lean.Meta.MetaM.run' (Lean.Meta.inferType body)
  addDecl (.thmDecl {name:=nm,levelParams:=[],type:=ty,value:=body})

def rowLit (nm : Name) (i : ℕ) : CoreM ℕ := do
  let .defnInfo d ← getConstInfo (.num nm i) | throwError "Missing literal row {nm} {i}."
  let .lit (.natVal x) := d.value | throwError "Expected a natural-number word in {nm} {i}."
  return x

def certify (nm rows : Name) (r s block : ℕ) : CoreM Expr := do
  unless r > 0 && block > 0 do throwError "Expected positive height and block size."
  let now ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let nt := mkConst ``Nat
  let q := mkConst rows
  let sw := mkRawNatLit s
  let mask := full s
  let marker := sent s
  let mut start := 0
  let mut z := 0
  let mut pr := mkApp2 (mkConst ``initial) q sw
  for _ in [0:(r+block-1)/block] do
    let n := min (r-start) block
    let prev := mkRawNatLit z
    for i in [start:start+n] do
      let row ← rowLit rows i
      z := merge marker z (Nat.land row mask)
    let last := start+n=r
    if last then TrackTint.Build.literal nm z
    let next := if last then mkConst nm else mkRawNatLit z
    let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) nt next
    let p := mkApp8 (mkConst ``TrackSlope.MaxQ.append) q sw (mkRawNatLit start)
      (mkRawNatLit n) prev next pr refl
    let goal := mkApp3 (mkConst ``Eq [.succ .zero]) nt
      (mkApp3 (mkConst ``TrackSlope.MaxQ.reduce) q (mkRawNatLit (start+n)) sw) next
    let name := if last then nm ++ `checked else Name.num nm start
    addDecl (.thmDecl {name:=name,levelParams:=[],type:=goal,value:=p})
    pr := mkConst name
    start := start+n
  IO.println s!"{nm} checked {r} × {s} lanes in {(← IO.monoMsNow)-now} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats."
  return pr

theorem pointValues (q : ℕ → ℕ) (r s z : ℕ) (e : reduce q r s = z)
    {T : Array Linear.Big} (h : Prices T q r s) (j : ℕ) :
    Linear.val (Cascade.maxQ T r s) j = (Dense.digit 32 z j:ℤ) :=
  values T q r s z h e j

theorem pointBound (q : ℕ → ℕ) (r s z : ℕ) (e : reduce q r s = z)
    {T : Array Linear.Big} (h : Prices T q r s) (j : ℕ) :
    Dense.digit 32 z j ≤ 65536 :=
  bounds T q r s z h e j

/-- Check the maximum of the supplied price words. The identification with
the published grid remains conditional on the separate price certificate. -/
def point (tag : String) (r s : ℕ) : CoreM Unit := do
  let source := Name.str `TrackPower ("W" ++ tag)
  let dest := Name.str `TrackSlope ("W" ++ tag)
  let nm := dest ++ `maxQ
  let rows := source ++ `prices
  let pr ← certify nm rows r s 64
  let terms := #[mkConst rows,mkRawNatLit r,mkRawNatLit s,mkConst nm,pr]
  declaration (dest ++ `maxQ_cond) (mkAppN (mkConst ``TrackSlope.MaxQ.pointValues) terms)
  declaration (dest ++ `bound_cond) (mkAppN (mkConst ``TrackSlope.MaxQ.pointBound) terms)

/-- Discharge the price hypothesis once the full window calculation is checked. -/
def finish (tag : String) : CoreM Unit := do
  let source := Name.str `TrackPower ("W" ++ tag)
  let dest := Name.str `TrackSlope ("W" ++ tag)
  let ok := source ++ `prices_ok
  let h ← getConstInfo ok
  let type := h.type.consumeMData
  unless type.isAppOfArity ``TrackPower.Window.PricesOK 4 do
    throwError "Expected a PricesOK declaration for {ok}."
  let table := type.getAppArgs[0]!
  declaration (dest ++ `maxQ_eq) (mkApp2 (mkConst (dest ++ `maxQ_cond)) table (mkConst ok))
  declaration (dest ++ `maxQ_bound) (mkApp2 (mkConst (dest ++ `bound_cond)) table (mkConst ok))

end TrackSlope.MaxQ
