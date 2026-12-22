module
public import TrackQuadrature.ValueStatic
import all TrackQuadrature.ValueStatic
public import TrackQuadrature.ValueFinish
import all TrackQuadrature.ValueFinish
@[expose] public section


namespace TrackWindowScore.Compiler
open Lean TrackPower TrackStability TrackQuadrature.Kernel ThreeSat
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def zLit (z : Z) := mkApp2 (mkConst ``Z.mk) (nat z.p) (nat z.n)
def ballLit (x : B) := mkApp2 (mkConst ``B.mk) (zLit x.c) (nat x.e)
def answerLit (t : Answer) :=
  mkApp4 (mkConst ``Answer.mk) (ballLit t.cost) (ballLit t.height)
    (ballLit t.linear) (ballLit t.squared)

structure Plan where
  band : Cascade.Band
  bandExpr : Expr
  x : Expr
  v : Expr
  d : Expr
  u : Expr
  xs : Array ℕ
  vs : Array ℕ
  ds : Array ℕ
  us : Array ℕ

def Plan.args (r : Plan) := #[r.bandExpr,r.x,r.v,r.d,r.u]

def input (id : String) (band : Cascade.Band) : CoreM Plan := do
  let pre := Name.str `TrackReference ("W"++id)
  let parent := Name.str `TrackPower ("W"++id)
  let b := mkConst (Name.str `ThreeSat.Window ("band"++id))
  let stamps ← chunks (mkConst (pre ++ `rows))
  let vs ← stamps.mapM (fun t => asN t.getAppArgs[0]!)
  let ds ← stamps.mapM (fun t => asN t.getAppArgs[1]!)
  let medium := Name.str `TrackMidpoint ("rows"++id)
  let xs ← (←chunks (mkConst medium)).mapM asN
  let us ← (List.range 166).mapM fun i => do
    asN (←asDef (Name.num (parent ++ `dualWords) i))
  return ⟨band,b,mkConst (pre ++ `x),mkConst (pre ++ `v),mkConst (pre ++ `d),
    mkConst (parent ++ `dual),xs.toArray,vs.toArray,ds.toArray,us.toArray⟩

def proposed (r : Plan) (i : ℕ) (fs : List Frame) : Answer :=
  let word (bits : ℕ) (a : Array ℕ) := fun (_ j : ℕ) => Dense.digit bits a[i]! j
  evalRow term r.band (word 48 r.xs) (word 48 r.vs) (word 48 r.ds) (word 64 r.us) i fs

def checkOne (ns : Name) (r : Plan) (i : ℕ) (verbose := false) : CoreM Answer := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let f := mkConst `TrackWindowScore.fast
  let base := frameName i
  let fs ← (←asList (←asDef base)).mapM frameOf
  let hint := proposed r i fs
  let entry := ns ++ `answer
  let ans := mkConst entry
  let ty := mkConst ``Answer
  putDef entry ty (answerLit hint)
  let tail := r.args ++ #[nat i,mkConst base]
  let lhs := mkAppN (mkConst ``evalRow) (#[f] ++ tail)
  let eq := ns ++ `eq
  let tk ← IO.monoMsNow
  prove eq (eqT ty lhs ans) (refl ty ans)
  let goal := mkAppN (mkConst ``beginRow) (r.args.push (nat i))
  let pr := mkAppN (mkConst ``row_ok) (#[f,mkConst `TrackWindowScore.fast.ok] ++
    tail ++ #[mkConst (base ++ `ok),ans,mkConst eq])
  prove ns (eqT ty goal ans) pr
  if verbose || i%32=0 then
    logMessage s!"{ns}, hints {tk-t} ms, kernel {(← IO.monoMsNow)-tk} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats"
  return hint

def table (ns : Name) (r : Plan) : CoreM (List Answer) := timed ns do
  let ty := mkConst ``Answer
  let mut indices := nilE (mkConst ``Nat)
  let mut answers := nilE ty
  let mut pr := refl (listType ty) answers
  let mut hints := []
  for i in (List.range 166).reverse do
    let row := Name.num (ns ++ `row) i
    let h ← checkOne row r i
    let entry := mkConst (row ++ `answer)
    pr := mkAppN (mkConst ``rows_cons) (r.args ++
      #[nat i,indices,entry,answers,mkConst row,pr])
    indices := consE (mkConst ``Nat) (nat i) indices
    answers := consE ty entry answers
    hints := h :: hints
  let out := ns ++ `rows
  putDef out (listType ty) answers
  let goal := mkAppN (mkConst ``Table) (r.args.push (mkConst out))
  prove (ns ++ `verified) goal pr
  return hints

def evaluate (id : String) (b : Cascade.Band) : CoreM Unit := do
  let ns := Name.str `TrackWindowScore ("W"++id)
  let parent := Name.str `TrackPower ("W"++id)
  let r ← input id b
  let rs ← table ns r
  let tags := [`vp,`vn,`a2,`b2,`e2].map (fun n => parent ++ n)
  let vs ← tags.mapM (fun n => do asN (←asDef n))
  let q : Slope.Totals := ⟨(vs[0]!:ℤ)-vs[1]!,vs[2]!,vs[3]!,vs[4]!⟩
  let value := finish b q (rs.foldl Answer.add Answer.zero).val
  let upper := value.hi*10^12/Enclosure.D
  logMessage s!"{ns} upper score floor in units of 10^(-12) = {upper}"
  let goal := mkAppN (mkConst ``test)
    (#[r.bandExpr] ++ (tags.map (fun n => mkConst n)).toArray ++ #[mkConst (ns ++ `rows)])
  yes (ns ++ `passed) goal

end TrackWindowScore.Compiler
