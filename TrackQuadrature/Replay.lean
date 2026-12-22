module
public import TrackQuadrature.HeaderBuilder
import all TrackQuadrature.HeaderBuilder
@[expose] public section


namespace TrackQuadrature.Kernel
open Lean SPA
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

structure Plan where
  data : Data
  defName : Name
  fnName : Name
  keep : Bool
  last : ℕ
  width : ℕ
  cache : ℕ := 64
  verbose : Bool := false

structure Piece where
  values : List Packet
  rows : Expr
  proof : Expr

def packetsType := listType (mkConst ``Packet)

def proofType (z : Plan) (start width : ℕ) (rows : Expr) :=
  mkApp6 (mkConst ``Replay) (mkConst z.defName) (boolE z.keep)
    (nat z.last) (nat start) (nat width) rows

def evalBlock (z : Plan) (start width : ℕ) : List Packet :=
  let d := z.data
  run z.keep d.param (modesFor d.hdr.ms z.last) (columnsFor d.hdr.ms d.root start width)

def leafCheck (ns : Name) (z : Plan) (start width : ℕ) : CoreM Piece := do
  let t ← IO.monoMsNow
  let d := mkConst z.defName
  let p := mkApp (mkConst ``Data.param) d
  let ms := mkApp (mkConst ``Header.ms) (mkApp (mkConst ``Data.hdr) d)
  let root := mkApp (mkConst ``Data.root) d
  let columns := mkApp4 (mkConst ``Fast.columnsFor) ms root (nat start) (nat width)
  let fs := mkConst (z.fnName ++ `fs)
  let target := mkApp4 (mkConst ``Fast.runAt) (boolE z.keep) p fs columns
  let values := evalBlock z start width
  let rhs := rowsE values
  let hint := ns ++ `rows
  let rows := mkConst hint
  putDef hint packetsType rhs
  let cmp := ns ++ `cmp
  let kb ← IO.monoMsNow
  let heart ← IO.getNumHeartbeats
  prove cmp (eqT packetsType target rows) (refl packetsType rows)
  let cp := mkAppN (mkConst ``leaf)
    #[d,boolE z.keep,nat z.last,nat start,nat width,fs,rows,mkConst (z.fnName ++ `linked),mkConst cmp]
  prove ns (proofType z start width rows) cp
  if z.verbose || start%32=0 then
    let finish ← IO.monoMsNow
    let msg := s!"{ns} [{start},{start+width}) hints {kb-t} ms, kernel {finish-kb} ms, {(← IO.getNumHeartbeats)-heart} raw heartbeats"
    IO.println msg
    if (← IO.getEnv "K3QUAD_TRACE") == some "1" then
      IO.FS.withFile "logs/replay-progress.log" .append fun out => out.putStrLn msg
    (← IO.getStdout).flush
  return ⟨values,rows,mkConst ns⟩

def cachePiece (ns : Name) (z : Plan) (start width : ℕ) (part : Piece) : CoreM Piece := do
  let hint := ns ++ `merged
  let rows := mkConst hint
  putDef hint packetsType (rowsE part.values)
  let cmp := ns ++ `compared
  prove cmp (eqT packetsType part.rows rows) (refl packetsType rows)
  let cp := mkAppN (mkConst ``changeRows) #[mkConst z.defName,boolE z.keep,nat z.last,
    nat start,nat width,part.rows,rows,part.proof,mkConst cmp]
  let name := ns ++ `replayed
  prove name (proofType z start width rows) cp
  return ⟨part.values,rows,mkConst name⟩

def joinPieces (z : Plan) (start m n : ℕ) (a b : Piece) : Piece :=
  let rows := mkApp2 (mkConst ``joinRows) a.rows b.rows
  let pr := mkAppN (mkConst ``branch) #[mkConst z.defName,boolE z.keep,nat z.last,
    nat start,nat m,nat n,a.rows,b.rows,a.proof,b.proof]
  ⟨joinRows a.values b.values,rows,pr⟩

partial def pieces (ns : Name) (z : Plan) (start width : ℕ) : CoreM Piece := do
  if width ≤ z.width || width ≤ 1 then
    return ← leafCheck (Name.num (ns ++ `tile) start) z start width
  let m := width/2
  let n := width-m
  let a ← pieces ns z start m
  let b ← pieces ns z (start+m) n
  let combined := joinPieces z start m n a b
  if z.cache ≤ width && width < z.cache*2 then
    return ← cachePiece (Name.num (ns ++ `chunk) start) z start width combined
  return combined

def replay (ns : Name) (z : Plan) (start width : ℕ) : CoreM Unit := timed ns do
  let value ← pieces ns z start width
  let result ← cachePiece (ns ++ `complete) z start width value
  putDef (ns ++ `rows) packetsType result.rows
  prove (ns ++ `proof) (proofType z start width (mkConst (ns ++ `rows))) result.proof
  if start = 0 && width = 1025 then
    let score := z.data.site result.values
    let lo := score.l.val*10^24/unit
    let hi := ceilDiv (score.h.val*10^24) unit
    IO.println s!"{ns} retained [{lo},{hi}] × 10^(-24)"

def positive (ns : Name) (z : Plan) : CoreM Unit := do
  replay ns z 0 1025
  let target := mkApp2 (mkConst ``Data.positive) (mkConst z.defName) (mkConst (ns ++ `rows))
  yes (ns ++ `accepted) target

end TrackQuadrature.Kernel
