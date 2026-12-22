module
public import TrackSlope.Fragments
import all TrackSlope.Fragments
public import TrackSlope.PriceCheck
import all TrackSlope.PriceCheck
@[expose] public section


/-! Check each small interval under a separate equality declaration, so
the kernel can discard its normalization cache before the next interval.
The final proof still applies the full verified row predicate, including
the comparison with the proposed aggregate and both packed words. -/
namespace TrackSlope.Split
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackPower.Window
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

theorem node (n m : ℕ) (f g : Evaluator) (u : Mode) (x y : Bag)
    (hx : f u = x) (hy : g u = y) : glue n m f g u = Bag.join n x y := by
  rw [glue,hx,hy]

theorem root (f : Evaluator) (u : Mode) (x y : Bag)
    (hx : f u = x) (hy : Gen.eqBag x y = true) : Gen.eqBag (f u) y = true := by
  rw [hx,hy]

structure Tree where
  program : Expr
  value : Expr
  proof : Expr
  next : Nat

def fragName (start n : ℕ) := if n == 20 then Priced.evaluator start else Priced.spanName start n

partial def build (nm : Name) (u q z : Expr) (index start n : ℕ) : CoreM Tree := do
  let f := mkConst (fragName start n)
  let N := mkRawNatLit
  if n ≤ Fragments.width then
    let val := mkApp5 (mkConst ``Fragments.take) q z (N index) (N start) (N n)
    let key := Name.num nm index
    let app := mkApp f u
    let ty := mkConst ``Bag
    prove key (eq ty app val) (mkApp3 (mkConst ``Gen.eqBag_eq) app val reflTrue)
    return ⟨f,val,mkConst key,index+1⟩
  let d := (n/40)*20
  let a ← build nm u q z index start d
  let b ← build nm u q z a.next (start+d) (n-d)
  let val := mkApp3 (mkConst ``Bag.join) (N d) a.value b.value
  let pr := mkApp9 (mkConst ``node) (N d) (N (n-d)) a.program b.program u
    a.value b.value a.proof b.proof
  return ⟨f,val,pr,b.next⟩

def row (id : String) (b : Band) (d : Gen.FromBand) (cache : Option Gen.Cache)
    (k : ℕ) : CoreM Expr := do
  let (a,m) ← Gen.rowArgs d b k
  let nm := Gen.nameFor id
  if let some c := cache then
    let proposal ← Fragments.propose c m 0 b.s
    Fragments.declarePieces nm k proposal.pieces
  let i := mkRawNatLit k
  let p := Gen.front k
  let x := mkConst (Gen.bagAt nm k)
  let s := Name.num (nm ++ `row) k
  let u := s ++ `mode
  declare u (mkConst ``Mode) (Gen.modeExpr m)
  let mode := mkConst u
  let q := mkConst (.num (nm ++ `prices) k)
  let z := mkConst (Fragments.piece nm k)
  let r ← build (s ++ `part) mode q z 0 0 b.s
  let h := mkApp6 (mkConst ``root) r.program mode r.value x r.proof reflTrue
  let du := Gen.duetExpr a.1 a.2
  let args := Priced.bandParts id b.s ++ #[mkConst (nm ++ `prepared),i,mkConst p,du,mode,x,Gen.proof p,
    reflTrue,reflTrue,refl (mkConst ``Mode) mode,h,refl (mkConst ``Nat) (mkRawNatLit 0)]
  prove s (mkApp4 (mkConst ``Each) (Gen.axis id) (Gen.phaseFor id) i x)
    (ShareCommon.shareCommon' (mkAppN (mkConst ``verified) args))
  return mkAppN (mkConst ``oneRow) (Gen.spanArgs id ++ #[i,mkConst s])

def checkRows (id : String) (b : Band) (start width : ℕ) : CoreM Unit := do
  unless width > 0 && start+width ≤ b.r do throwError "Invalid front row range"
  let d ← Gen.fromBand id (start+width)
  let known := (← getEnv).contains (Fragments.piece (Gen.nameFor id) start)
  let cache ← if known then pure none else some <$> Gen.prepare b.s
  let t ← IO.monoMsNow
  let mut ps := #[]
  for k in [start:start+width] do
    let time ← IO.monoMsNow
    let hb ← IO.getNumHeartbeats
    ps := ps.push (← row id b d cache k)
    if (k-start)%10 == 0 || k+1 == start+width then
      IO.println s!"Split band {id} from {start}: {k-start+1}/{width} × {b.s} cells in {(← IO.monoMsNow)-t} ms, last {(← IO.monoMsNow)-time} ms, {(← IO.getNumHeartbeats)-hb} hb."
      (← IO.getStdout).flush
  Gen.makeSpan id start width (Gen.gatherPF id start width (fun i => ps[i-start]!))

#print axioms node
#print axioms root
end TrackSlope.Split
