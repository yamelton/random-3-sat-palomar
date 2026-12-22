module
public import TrackQuadrature.ValueEngine
import all TrackQuadrature.ValueEngine
@[expose] public section


/-! Diagnostic arithmetic for proposed replacement dual words and totals.
Only the optional certificate phase submits the per-row equations to Lean. -/
namespace TrackWindowScore.Compiler.Stair
open Lean ThreeSat Enclosure TrackQuadrature.Kernel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def load (id : String) (band : Cascade.Band) (source : Name) (us : Array ℕ) :
    CoreM Plan := do
  let pre := Name.str `TrackReference ("W"++id)
  let stamps ← chunks (mkConst (pre ++ `rows))
  let vs ← stamps.mapM (fun t => asN t.getAppArgs[0]!)
  let ds ← stamps.mapM (fun t => asN t.getAppArgs[1]!)
  let medium := Name.str `TrackMidpoint ("rows"++id)
  let xs ← (←chunks (mkConst medium)).mapM asN
  unless xs.length=166 && vs.length=166 && ds.length=166 && us.size=166 do
    throwError "expected 166 rows in each score input"
  let b := mkConst (Name.str `ThreeSat.Window ("band"++id))
  return ⟨band,b,mkConst (pre ++ `x),mkConst (pre ++ `v),mkConst (pre ++ `d),
    mkConst (source ++ `dual),xs.toArray,vs.toArray,ds.toArray,us⟩

def compute (r : Plan) (q : Slope.Totals) : CoreM Box := do
  let mut total := Answer.zero
  for i in [0:166] do
    let fs ← (←asList (←asDef (frameName i))).mapM frameOf
    total := total.add (proposed r i fs)
  return finish r.band q total.val

def report (source : Name) (value : Box) : CoreM Unit := do
  let a := value.lo*10^12/D
  let h := value.hi*10^12/D
  let margin := (-54*D-value.hi*10^9)*10^3/D
  let passes := decide (value.hi*10^9 ≤ -54*D)
  IO.println s!"{source} score diagnostic at denominator 2^260"
  IO.println s!"lo = {value.lo}"
  IO.println s!"hi = {value.hi}"
  IO.println s!"floors at 10^(-12) = [{a},{h}], margin floor = {margin}, passes = {passes}"
  (← IO.getStdout).flush

def raw (id : String) (b : Cascade.Band) (source : Name) (us : Array ℕ)
    (vp vn a2 b2 e2 : ℕ) : CoreM Unit := timed source do
  let r ← load id b source us
  report source (←compute r ⟨(vp:ℤ)-vn,a2,b2,e2⟩)

def words (source : Name) : CoreM (Array ℕ) := do
  let us ← (List.range 166).mapM fun i => do
    asN (←asDef (Name.num (source ++ `dualWords) i))
  return us.toArray

def totals (source : Name) : CoreM Slope.Totals := do
  let read (n : Name) := do asN (←asDef (source ++ n))
  return ⟨((←read `vp):ℤ)-(←read `vn),←read `a2,←read `b2,←read `e2⟩

def diagnose (id : String) (b : Cascade.Band) (source : Name) : CoreM Unit :=
  timed source do
    let r ← load id b source (←words source)
    report source (←compute r (←totals source))

def verify (id : String) (b : Cascade.Band) (source target : Name) : CoreM Unit := do
  let r ← load id b source (←words source)
  let rows ← table target r
  let value := finish b (←totals source) (rows.foldl Answer.add Answer.zero).val
  report source value
  let tags := [`vp,`vn,`a2,`b2,`e2].map (fun n => mkConst (source ++ n))
  let goal := mkAppN (mkConst ``test)
    (#[r.bandExpr] ++ tags.toArray ++ #[mkConst (target ++ `rows)])
  yes (target ++ `passed) goal

end TrackWindowScore.Compiler.Stair
