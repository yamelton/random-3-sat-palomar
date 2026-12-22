module
public import TrackReference.WindowBasis
import all TrackReference.WindowBasis
public import TrackMidpoint.Inputs
import all TrackMidpoint.Inputs
public import TrackMidpoint.Coverage
import all TrackMidpoint.Coverage
@[expose] public section


namespace TrackReference.Windows
open ThreeSat Packet Enclosure
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def gasSquare (x : Box) :=
  let v := ((1:Box)*1)*x
  v*v

theorem gas_pow_zero (x : Box) : x.pow 0 = 1 := by rw [Box.pow]; simp

theorem gas_pow_one (x : Box) : x.pow 1 = ((1:Box)*1)*x := by
  rw [Box.pow]
  simp [gas_pow_zero]

theorem gas_pow_two (x : Box) : x.pow 2 = gasSquare x := by
  rw [Box.pow]
  simp [gas_pow_one,gasSquare]

theorem gas_pow_four (x : Box) : x.pow 4 = gasSquare x * gasSquare x := by
  rw [Box.pow]
  simp [gas_pow_two]

def gas (high t budget : ℤ) :=
  let u := Box.rat t Limit.scale
  let a := gasSquare (u*u+u+1)
  let b := gasSquare u * gasSquare u * (u.scale 2 + 1)
  let g := u.scale 2 * gasSquare (u+1) * (u*u + Box.int 2)
  decide (0 < t ∧
    ((Box.rat budget Tint.R)*g -
      Phase.rateBox*(a*(Box.rat high Limit.span)+b*(Box.rat 2547 10000))).lo ≥ 0)

theorem gas_ok (b : Cascade.Band) (h : gas b.h1 b.t b.gas = true) :
    Limit.gasCheck b.h1 b.t b.gas = true := by
  simpa only [Limit.gasCheck,gas_pow_two,gas_pow_four,gas] using h

end TrackReference.Windows

namespace TrackReference.Windows.Build
open ThreeSat Enclosure TrackPower TrackPower.Window TrackPower.Moment
open TrackPower.Moment.Generate TrackBatch Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def finish (name : Name) (id : String) (band : Cascade.Band) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let b := mkConst (Name.str `ThreeSat.Window ("band" ++ id))
  let X := mkConst (Name.str `ThreeSat.Window ("input" ++ id))
  let xs := mkConst (Name.str `TrackMidpoint ("rows" ++ id))
  let hx := mkConst (Name.str `TrackMidpoint ("input" ++ id ++ "_eq"))
  let cover := mkConst (Name.str `TrackMidpoint ("covers" ++ id))
  let r := mkRawNatLit (Limit.loss band.h0).toNat
  let T := mkConst (name ++ `sides)
  let V := mkConst (name ++ `base)
  let L := mkConst (name ++ `rows)
  let C := mkConst (name ++ `columns)
  let hv := mkConst (name ++ `faces)
  let ht := mkConst (name ++ `sides.ok)
  let hl := mkConst (name ++ `rows.ok)
  let hc := mkConst (name ++ `columns.ok)
  let size := refl nat (mkRawNatLit 166)
  let loss := refl signed (mkApp (mkConst `Int.ofNat) r)
  let gasBill := mkApp2 (mkConst `TrackReference.Windows.gas_ok) b reflTrue
  let proof := mkAppN (mkConst `TrackReference.Windows.close)
    #[b,X,xs,r,T,V,L,C,size,hx,loss,ht,hv,reflTrue,hl,reflTrue,hc,reflTrue,cover,gasBill,reflTrue]
  let ev := mkApp5 (mkConst `TrackReference.Windows.Evidence) b X xs L C
  let verified := name ++ `verified
  prove verified ev proof
  let result := mkConst verified
  let matrix := mkConst `TrackPower.Window.Mat
  let pairs := mkConst `TrackPower.Window.Columns
  constant (name ++ `x) matrix (mkApp (mkConst `TrackReference.Windows.xMat) xs)
  constant (name ++ `v) matrix (mkApp (mkConst `TrackReference.Windows.vMat) L)
  constant (name ++ `d) matrix (mkApp (mkConst `TrackReference.Windows.dMat) L)
  constant (name ++ `c) pairs (mkApp (mkConst `TrackReference.Windows.lookupColumn) C)
  let G := mkApp2 (mkConst `TrackPower.Window.grid) b X
  let F := mkApp2 (mkConst `TrackPower.Window.shifts) G b
  let goal := mkApp4 (mkConst `TrackPower.Window.GridOK) G
    (mkConst (name ++ `x)) (mkConst (name ++ `v)) (mkConst (name ++ `d))
  prove (name ++ `grid_ok) goal
    (mkApp6 (mkConst `TrackReference.Windows.Evidence.grid_ok) b X xs L C result)
  let rhs := mkApp2 (mkConst `TrackPower.Window.BundleOK) F (mkConst (name ++ `c))
  prove (name ++ `bundle_ok) rhs
    (mkApp6 (mkConst `TrackReference.Windows.Evidence.bundle_ok) b X xs L C result)
  let test := mkApp7 (mkConst `ThreeSat.Window.early)
    (mkConst `ThreeSat.Packet.left) (mkConst `ThreeSat.Packet.right)
    (mkConst `ThreeSat.Radar.frontData) (mkConst `ThreeSat.Radar.rearData) b G F
  prove (name ++ `early) (equals (mkConst `Bool) test (boolLit true))
    (mkApp6 (mkConst `TrackReference.Windows.Evidence.early) b X xs L C result)
  log verified t h

def certify (id : String) (band : Cascade.Band) (step : Nat) (pilot := false) : CoreM Unit := do
  let name := Name.str `TrackReference ("W" ++ id)
  let wordName := Name.str `TrackMidpoint ("rows" ++ id)
  tables `TrackReference.Windows.Basis name wordName band step pilot
  unless pilot do finish name id band

end TrackReference.Windows.Build

namespace TrackReference.Windows.Build
open Lean TrackBatch

def naturalField (e : Expr) : CoreM Nat := do
  let .lit (.natVal n) := e | throwError "expected a natural literal in the window certificate"
  return n

partial def pieces (e : Expr) (out : Array Expr) : CoreM (Array Expr) := do
  if e.isConst then
    let .defnInfo d ← getConstInfo e.constName! | throwError "expected a window data definition"
    return ← pieces d.value out
  if e.isAppOfArity `List.append 3 then
    let left ← pieces e.appFn!.appArg! out
    return ← pieces e.appArg! left
  if e.isAppOfArity `List.cons 3 then
    return ← pieces e.appArg! (out.push e.appFn!.appArg!)
  if e.isAppOfArity `List.nil 1 then return out
  throwError "expected a literal list of window data"

def loadRows (name : Name) : CoreM (Array Stamp) := do
  let terms ← pieces (mkConst name) #[]
  terms.mapM fun e => do
    let #[v,d,u,f,ok] := e.getAppArgs | throwError "expected Stamp"
    return ⟨← naturalField v,← naturalField d,← naturalField u,
      ← naturalField f,ok.isConstOf `Bool.true⟩

def loadColumns (name : Name) : CoreM (Array Radix.Data) := do
  let terms ← pieces (mkConst name) #[]
  terms.mapM fun e => do
    let #[w,t] := e.getAppArgs | throwError "expected radix data"
    return ⟨← naturalField w,← naturalField t⟩

end TrackReference.Windows.Build
