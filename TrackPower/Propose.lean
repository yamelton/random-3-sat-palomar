module
public import TrackPower.Parts
import all TrackPower.Parts
public import TrackMidpoint.Transpose
import all TrackMidpoint.Transpose
@[expose] public section


/-! Candidate row values. These functions run outside the logical
proof. A discrepancy with the symbolic program is a kernel error. -/
namespace TrackPower.Window.Gen
open Lean ThreeSat TrackMidpoint TrackMidpoint.Build
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def readN (n : Name) : CoreM Nat := do
  let .defnInfo d ← getConstInfo n | throwError "Expected {n}"
  literal d.value

def readWords (name : Name) (n : Nat) := (Array.range n).mapM fun i => readN (Name.num name i)

structure Cache where
  large : Array Nat
  small : Array Nat
  gamma : Array Nat
  catalog : Array (Array TrackSlope.Fixed)
  rows : Array PackedBeam

def prepare (n : Nat) : CoreM Cache := do
  let a ← readN `TrackSlope.compactLarge
  let b ← readN `TrackSlope.compactSmall
  let words ← readWords `TrackSlope.gammaRows 27
  let base ← readWords `TrackSlope.catalogRows 81
  let mut rows := #[]
  for j in [0:(n+199)/200] do
    rows := rows ++ (← loadRows true j)
  return {
    large:=(Array.range 833).map (TrackTint.slice 176 a)
    small:=(Array.range 1024).map (TrackTint.slice 176 b)
    gamma:=(Array.range 53249).map (fun i => TrackSlope.gammaAt (words.getD · 0) i)
    catalog:=base.map fun z =>
      (Array.range 729).map fun i => TrackSlope.fields (TrackTint.slice 208 z i)
    rows
  }

def expAt (c : Cache) (i : Nat) : TrackSlope.Up :=
  let v := c.large.getD (i/1024) 0 * c.small.getD (i%1024) 0
  ⟨(v >>> 204)+1,if i == 425984 then 2 else 1⟩

def step (c : Cache) (m : Mode) (q : PackedBeam) :=
  let j := q.key.1
  let x := (c.catalog.getD (j+m.row) #[]).getD (drift m.ref (frequency q)) default
  let y := TrackSlope.unpackRoof m.top j
  let z := point m q.re.word q.im.word (q.re.total <<< 50) (q.im.total <<< 50)
  TrackSlope.evalQuick (expAt c) (c.gamma.getD · 0) x y (m.mass*q.wt.toNat) z.p z.n m.cut

def candidate (c : Cache) (m : Mode) (start n : Nat) : Bag := Id.run do
  let mut row := Bag.empty
  let mut p := 0
  for i in [0:(n+63)/64] do
    let mut t := Bag.empty
    let size := min 64 (n-i*64)
    for j in [0:size] do
      let some q := c.rows[start+i*64+j]? | return Bag.empty
      let cell := step c m q
      t := Bag.join j t (Bag.single q cell)
    row := Bag.join p row t
    p := p+size
  return row

def eqBag (x y : Bag) :=
  Nat.beq x.q y.q && Nat.beq x.atot y.atot &&
    Nat.beq x.bad y.bad && Nat.beq x.vp y.vp && Nat.beq x.vn y.vn &&
    Nat.beq x.a2 y.a2 && Nat.beq x.b2 y.b2 && Nat.beq x.e2 y.e2 &&
    Nat.beq x.re y.re && Nat.beq x.im y.im

theorem eqBag_eq (x y : Bag) (h : eqBag x y = true) : x = y := by
  cases x
  cases y
  simpa only [eqBag,Bool.and_eq_true,Nat.beq_eq,Bag.mk.injEq,and_assoc] using h

def certifyBag (pr : Name) (outExpr value : Expr) : CoreM Unit := do
  let ty := mkConst ``Bag
  let bit := mkApp2 (mkConst ``eqBag) outExpr value
  prove (pr ++ `bits) (eq (mkConst ``Bool) bit (mkConst ``Bool.true)) reflTrue
  prove pr (eq ty outExpr value) (mkApp3 (mkConst ``eqBag_eq) outExpr value (mkConst (pr ++ `bits)))

def propose (pr : Name) (c : Cache) (m : Mode) (prog : Name) (start n : Nat) : CoreM Unit := do
  let t ← IO.monoMsNow
  let x := candidate c m start n
  let nm := pr ++ `value
  declare nm (mkConst ``Bag) (valueExpr x)
  let t' ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let app := mkApp (mkConst prog) (modeExpr m)
  certifyBag pr app (mkConst nm)
  IO.println s!"{pr}, {n} cells, bad {x.bad}, {(← IO.monoMsNow)-t'} ms kernel, {t'-t} ms generation, {(← IO.getNumHeartbeats)-h}hb."
  (← IO.getStdout).flush

end TrackPower.Window.Gen
