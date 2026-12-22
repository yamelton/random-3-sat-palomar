module
public import TrackOrbitPanel.Quick
import all TrackOrbitPanel.Quick
public meta import TrackOrbitPanel.Quick
public import TrackOrbitPanel.RunSource
import all TrackOrbitPanel.RunSource
public meta import TrackOrbitPanel.RunSource
@[expose] public section


/-! Exact constants and trajectory witnesses for the unsigned computation. Every image uses one checked Boolean equality. -/
namespace OrbitPanel.Speed
open Lean SPA SPA.Global
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

open Run
set_option maxHeartbeats 0

def candidate (u : Params) (a : Model) (k i : ℕ) (x : Vec) : Option Tape :=
  let v := (prepare a.tables x k i).2
  let f := prepareF u a.matrices v
  let dv : Array N := Array.ofFn fun j : Fin 1235 => node u a.digits v f j
  let d := fun j : ℕ => dv[j]!
  let w := prepareU u a.matrices d
  let z := row u a.matrices v d w
  bif Nat.ble 1 v.q.nat && v.dq.ge0 && v.tail.ge0 &&
    all 64 (fun j => (v.center j).ge0 && (v.radii j).ge0 && (v.top j).ge0) &&
    all 1235 (fun j => (d j).ok) && Nat.beq w.e.b 0 && all 64 (fun j => (z j).good)
  then some (Run.pack z) else none

/-- The selected checker proves an ordinary image equation. The pair
records the names of its Boolean function and its conversion theorem. -/
structure Checker where
  functionName : Name
  conversion : Name

def baseline : Checker := ⟨`OrbitPanel.Speed.test,`OrbitPanel.Speed.reduce⟩

def checkStep (c : Checker) (s : Spec) (u : Params) (i n : ℕ) (x : Value) : CoreM (Value × Expr) := do
  let st ← IO.monoMsNow
  let some z := candidate u s.model s.k i x.vec
    | return ← s.checkStep i n x
  let v : Value := ⟨z.vec,tapeTerm z⟩
  let name := Name.num (s.key i ++ `image) n
  let k := mkRawNatLit s.k
  let j := mkRawNatLit i
  Rows.check name (mkApp6 (mkConst c.functionName)
    (mkConst `OrbitPanel.Speed.values) (mkConst s.constModel) k j x.term v.term)
  IO.println s!"Checked {name} in {(← IO.monoMsNow)-st} ms."
  (← IO.getStdout).flush
  let h := mkApp5 (mkConst c.conversion) k j x.term v.term (mkConst name)
  return (v,h)

def panel (checker : Checker) (s : Spec) (u : Params) (i : ℕ) : CoreM Unit := Rows.timed s!"Panel {s.k}/{i}" do
  let a := mkConst s.constModel
  let k := mkRawNatLit s.k
  let j := mkRawNatLit i
  let c := mkApp (mkConst s.constCells) j
  let v := s.cells i
  let (x,hx) ← checkStep checker s u i 0 ⟨v.outer,mkApp (mkConst `OrbitPanel.Cell.outer) c⟩
  let sx ← s.margin i `inside (mkApp (mkConst `OrbitPanel.imageCut) k) x
  let mut y : Value :=
    ⟨initial s.model.tables,mkApp (mkConst `OrbitPanel.initial) (mkApp (mkConst `OrbitPanel.Model.tables) a)⟩
  let mut hy := mkApp3 (mkConst `OrbitPanel.Chain.start) a k j
  for n in [:v.steps] do
    let (z,hz) ← checkStep checker s u i (n+1) y
    hy := mkApp8 (mkConst `OrbitPanel.Chain.step) a k j (mkRawNatLit n) y.term z.term hy hz
    y := z
  let sy ← s.margin i `enters (mkConst `OrbitPanel.entryCut) y
  let claim := mkApp4 (mkConst `OrbitPanel.Finished) a k j c
  let proof := mkAppN (mkConst `OrbitPanel.finish) #[a,k,j,c,x.term,y.term,hx,sx,hy,sy]
  Rows.prove (s.key i ++ `valid) claim proof

def tune (m : PM) : Tune := ⟨m.width,m.err.nat⟩
def params (m : Matrices) : Params :=
  let b := fun i => (m.plus (i/64) (i%64)).grid
  let pack := fun (n : ℕ) (f : ℕ → ℕ) =>
    iter n 0 fun i a => Nat.add a (Nat.shiftLeft (f i) (Nat.mul i 160))
  ⟨tune m.coeff,tune m.absCoeff,tune m.curvature,tune m.weights,tune m.absWeights,tune m.products,
   pack 1216 (fun i => (b i).l.debt),pack 1216 (fun i => (b i).h.nat),
   pack 1235 (fun i => (m.tail i).nat)⟩

def tuneTerm (u : Tune) :=
  mkApp2 (mkConst `OrbitPanel.Speed.Tune.mk) (mkRawNatLit u.width) (mkRawNatLit u.err)
def paramsTerm (u : Params) :=
  mkApp9 (mkConst `OrbitPanel.Speed.Params.mk) (tuneTerm u.a) (tuneTerm u.b) (tuneTerm u.c)
    (tuneTerm u.w) (tuneTerm u.x) (tuneTerm u.j) (mkRawNatLit u.minus)
      (mkRawNatLit u.plus) (mkRawNatLit u.tail)

run_cmd Lean.Elab.Command.liftCoreM do
  let m ← matricesRead
  let u := params m
  Rows.define `OrbitPanel.Speed.values (mkConst `OrbitPanel.Speed.Params) (paramsTerm u)

run_cmd Lean.Elab.Command.liftCoreM do
  let value := mkConst `OrbitPanel.Speed.values
  Rows.check `OrbitPanel.Speed.pass (mkApp2 (mkConst `OrbitPanel.Speed.Params.test)
    value (mkConst `OrbitPanel.matrices))

theorem values_exact : values.Exact matrices := Params.checked pass

theorem reduce (k i : ℕ) (x y : Vec) (h : test values model k i x y=true) :
    model.check k i x y=true := correct (a:=model) values_exact h

#print axioms reduce

def proveUsing (checker : Checker) (k start stop : ℕ) : CoreM Unit := do
  let m ← matricesRead
  let u := params m
  let s := runSpec m k
  for i in [start:stop] do panel checker s u i

def provePanels := proveUsing baseline

end OrbitPanel.Speed

