module
public import TrackQuadrature.ValueCompile
import all TrackQuadrature.ValueCompile
public import TrackQuadrature.LiteralRead
import all TrackQuadrature.LiteralRead
@[expose] public section


namespace TrackWindowScore.Compiler
open Lean TrackPower TrackStability TrackReference.Windows TrackQuadrature.Kernel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

partial def chunks (e : Expr) : CoreM (List Expr) := do
  if let .const n _ := e then return ← chunks (←asDef n)
  if e.isAppOfArity ``List.append 3 then
    let a := e.getAppArgs
    return (←chunks a[1]!) ++ (←chunks a[2]!)
  if e.isAppOfArity ``List.cons 3 then
    return e.appFn!.appArg! :: (←chunks e.appArg!)
  if e.isAppOfArity ``List.nil 1 then return []
  throwError "expected a literal list of window data"

def nodeOf (e : Expr) : CoreM Node := do
  let a := e.getAppArgs
  return ⟨←asN a[0]!,←asN a[1]!,←asN a[2]!⟩

def sheetOf (e : Expr) : CoreM Sheet := do
  let a := e.getAppArgs
  return ⟨←asN a[0]!,←asN a[1]!,a[2]!.isConstOf ``Bool.true⟩

def qOf (e : Expr) : CoreM Q := do
  let a := e.getAppArgs
  return ⟨←asN a[0]!,←asN a[1]!⟩

def frameOf (e : Expr) : CoreM Frame := do
  let a := e.getAppArgs
  return ⟨←qOf a[0]!,←qOf a[1]!,←qOf a[2]!,←qOf a[3]!,←qOf a[4]!,←qOf a[5]!⟩

def qLit (x : Q) := mkApp2 (mkConst ``Q.mk) (nat x.m) (nat x.e)
def frameLit (s : Frame) :=
  mkApp6 (mkConst ``Frame.mk) (qLit s.t) (qLit s.f) (qLit s.a)
    (qLit s.h) (qLit s.diag) (qLit s.polar)

def frameName (i : ℕ) := Name.num `TrackWindowScore.base i
def staticRows (start stop : ℕ) : CoreM Unit := do
  let lx := (← (←chunks (mkConst ``leftNodes)).mapM nodeOf).toArray
  let ry := (← (←chunks (mkConst ``rightNodes)).mapM nodeOf).toArray
  let diag := (← (←chunks (mkConst ``sheets)).mapM sheetOf).toArray
  let pole ← sheetOf (←asDef ``polar)
  for i in [start:stop] do
    let t ← IO.monoMsNow
    let h ← IO.getNumHeartbeats
    let fs := (List.range 91).map fun j =>
      buildFrame lx[i]! ry[j]! (unpack diag[i]! j) (unpack pole j)
    let name := frameName i
    let ty := listType (mkConst ``Frame)
    putDef name ty (list ``Frame (fs.map frameLit))
    let lhs := mkApp (mkConst ``frames) (nat i)
    prove (name ++ `ok) (eqT ty lhs (mkConst name)) (refl ty (mkConst name))
    if i%16=0 || stop-start≤4 then
      logMessage s!"{name} in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats"

end TrackWindowScore.Compiler
