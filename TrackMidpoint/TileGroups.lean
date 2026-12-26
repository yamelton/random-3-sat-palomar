module
public import TrackMidpoint.LowOptimize
import all TrackMidpoint.LowOptimize
public import TrackMidpoint.LowDirect
import all TrackMidpoint.LowDirect
@[expose] public section


/-! Submit several neighboring tile equations in one conjunction so that
the identical weighted vectors can be reused during kernel checking. -/
namespace TrackMidpoint.Low.Groups
open Lean TrackBatch TrackPower.Dense Emit Optimize
set_option Elab.async false
set_option maxHeartbeats 0

/-- Optional progress log for long, single-threaded kernel checks. -/
def report (start : Nat) (msg : String) : IO Unit := do
  let some file ← IO.getEnv "TRACK_MIDPOINT_TRACE" | return ()
  let now ← IO.monoMsNow
  IO.FS.withFile file .append fun f => f.putStrLn s!"{now-start}ms  {msg}"

/-- The suffix can share a program when the diagonal 2×2 blocks agree
and the off-diagonal 2×2 blocks agree. Every specialization is subsequently
checked against the appropriate entries of the actual form table. -/
def commonStart (T : Array Nat) (r : Nat) : Nat := Id.run do
  if r == 0 then return 0
  let z := T[r-1]!
  for u in [:25] do
    let pos := 20*(u/5)+2*(u%5)
    let ref := if u/5 == u%5 then 0 else 2
    for j in [0,1,10,11] do
      if digit 64 z (pos+j) != digit 64 z (ref+j) then return r
  let mut h := r-1
  for _ in [:r-1] do
    if T[h-1]! != z then break
    h := h - 1
  return h

structure Shared where
  program : Name
  start : Nat
  sums : Array Nat

def shared (s : Session) (h slot : Nat) : CoreM Shared := do
  let r := s.A.size
  let q := Name.num (s.name ++ `common) slot
  Build.declare q (mkConst ``Program.Compact) (unrollRange s #[] slot false h r)
  let a := s.A.extract h r
  let v := part a (s.T.extract h r) (slot/5) (slot%5)
  let mut sums := #[]
  for d in [:21] do
    let u := Name.num q d
    let z := rawSum a v d
    sums := sums.push z
    let rhs := mkApp2 (mkConst q) (mkConst ``Nat.add)
      (mkApp (mkConst ``Direct.source) (mkRawNatLit d))
    let ty := mkConst ``Nat
    Build.declare u ty (CertificateWord.encode z)
    Build.prove (u ++ `ok) (Build.eq ty (mkConst u) rhs) (Build.refl ty (mkConst u))
  return ⟨q,h,sums⟩

def prepareSplit (s : Session) (q : Shared) (slot : Nat) : CoreM Unit := do
  let #[_,M,T,_] := s.pred.getAppArgs | throwError "expected a slice predicate"
  let target := programId s.name false slot
  let ty := mkConst ``Program.Compact
  let h := mkRawNatLit q.start
  let t := mkRawNatLit (s.A.size-q.start)
  let a := mkRawNatLit (slot/5)
  let b := mkRawNatLit (slot%5)
  Build.declare target ty (unrollRange s #[] slot false 0 q.start)
  let first := mkApp5 (mkConst ``Program.compact) h M T a b
  let last := mkApp6 (mkConst ``Direct.suffix) h t M T a b
  Build.prove (target ++ `ok) (Build.eq ty (mkConst target) first) (Build.refl ty (mkConst target))
  Build.prove (target ++ `tail) (Build.eq ty (mkConst q.program) last)
    (Build.refl ty (mkConst q.program))

def group (s : Session) (q : Shared) (A : Array LowRows.Row)
    (v : Array (Nat × Nat)) (first size : Nat) (log := false) :
    CoreM (Array Index.Build.Value) := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let #[_,M,T,sx] := s.pred.getAppArgs | throwError "expected a slice predicate"
  if size == 0 || first/21 != (first+size-1)/21 then throwError "invalid tile grouping"
  let target := programId s.name false (first/21)
  let mut entries := #[]
  let mut facts := #[]
  let mut lefts := #[]
  let mut body := mkConst ``True
  let mut proof := mkConst ``True.intro
  for p in [first:first+size] do
    let u := Name.num q.program (p%21)
    let z := finish s.A.size s.sx (rawSum A v (p%21) + q.sums[p%21]!)
    let name := Name.num (s.name ++ `tiles) p
    Build.declare name (mkConst ``Nat) (Build.tagged p z)
    let h := mkAppN (mkConst ``Direct.split_valid)
      #[mkRawNatLit q.start,mkRawNatLit (s.A.size-q.start),M,T,sx,mkRawNatLit p,mkConst name,
        mkConst target,mkConst q.program,mkConst u,mkConst (target ++ `ok),mkConst (target ++ `tail),
        mkConst (u ++ `ok),Build.refl (mkConst ``Nat) (mkConst name)]
    let q := mkApp2 s.pred (mkRawNatLit p) (mkConst name)
    entries := entries.push (mkConst name)
    facts := facts.push q
    lefts := lefts.push body
    proof := mkApp4 (mkConst ``And.intro) body q proof h
    body := mkApp2 (mkConst ``And) body q
  let id := Name.num (s.name ++ `checked) first
  let tc ← IO.monoMsNow
  Build.prove id body proof
  let mut pr := mkConst id
  let mut out := #[]
  for k in [:size] do
    let i := size-1-k
    let h := mkApp3 (mkConst ``And.right) lefts[i]! facts[i]! pr
    out := out.push (⟨entries[i]!,h⟩ : Index.Build.Value)
    pr := mkApp3 (mkConst ``And.left) lefts[i]! facts[i]! pr
  if log then
    IO.println s!"{id} ×{size}: {tc-t}+{(← IO.monoMsNow)-tc}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
    (← IO.getStdout).flush
  return out.reverse

def generateTiles (name : Name) (r : Nat) (t : Expr) (T : Array Nat) (width : Nat) : CoreM Unit := do
  let t₀ ← IO.monoMsNow
  if width == 0 || 21%width != 0 then throwError "invalid width"
  report t₀ s!"{name} loading {r} front rows"
  let A ← front r
  report t₀ "checking row sum"
  let s ← setup name A T t
  report t₀ "row sum checked"
  let h := commonStart s.T r
  let frontRows := s.A.extract 0 h
  let diag ← shared s h 0
  let off ← shared s h 1
  IO.println s!"{name} shares {r-h}/{r} rows across 25 slots"
  let mut xs := #[]
  for slot in [:25] do
    let q := if slot/5 == slot%5 then diag else off
    let v := part frontRows s.T (slot/5) (slot%5)
    report t₀ s!"specializing program {slot+1}/25"
    prepareSplit s q slot
    report t₀ s!"program {slot+1}/25 checked"
    for d in [:21/width] do
      let p := slot*21+d*width
      xs := xs ++ (← group s q frontRows v p width (p ≤ width || (d+1)*width == 21))
      report t₀ s!"{xs.size}/525 tiles checked"
    IO.println s!"{name} checked {xs.size}/525 tiles in {(← IO.monoMsNow)-t₀}ms"
    (← IO.getStdout).flush
  let _ ← Index.Build.table (name ++ `tiles) (mkConst ``Nat) s.pred xs
  report t₀ "tile table checked"

end TrackMidpoint.Low.Groups
