module
public import TrackSlope.PriceProgram
import all TrackSlope.PriceProgram
public meta import TrackSlope.PriceProgram
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackSlope.Raw.priceProgram `TrackSlope.priceKernel

namespace TrackSlope.Priced
open TrackPower.Window TrackPower.Window.Gen TrackMidpoint
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable def act (m : Mode) : Inputs TrackSlope.Cell :=
  fun j t w r i cr ci =>
    let x := TrackSlope.fixed (Nat.add j m.row) (drift m.ref t)
    let y := TrackSlope.unpackRoof m.top j
    let z := point m r i cr ci
    TrackSlope.priceKernel j x y (Nat.mul m.mass w) z.p z.n m.cut

noncomputable def accumulate : List PackedBeam → Evaluator
  | [] => fun _ => Bag.empty
  | q::qs => fun u => Bag.join 1 (Bag.single q (useBeam (act u) q)) (accumulate qs u)

def Exact := ∀ j, Price.eval Price.heights Price.words j = quick

theorem act_eq (h : Exact) (m : Mode) : act m = TrackPower.Window.act m := by
  funext j t w r i cr ci
  simp only [act,TrackPower.Window.act,TrackSlope.priceKernel.correct,h j]

theorem accumulate_eq (h : Exact) (xs : List PackedBeam) :
    accumulate xs = TrackPower.Window.accumulate xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    funext u
    simp only [accumulate,TrackPower.Window.accumulate,act_eq h,ih]

open Lean TrackMidpoint.Build

def body (start : ℕ) (qs : Array PackedBeam) : Expr := Id.run do
  let mut t := Agg.empty
  for k in [0:qs.size] do
    let j := qs.size-k-1
    let some b := qs[j]? | continue
    let c := Raw.pricedCell b.key.1 (argument (start+j) (mkBVar 0) b)
    t := Agg.join 1 (Agg.single (start+j) b c) t
  return ShareCommon.shareCommon' (mkLambda `mode .default (mkConst ``Mode) t.put)

def script (nm : Name) (start : Nat) (xs : Expr) (qs : Array PackedBeam) : CoreM Unit := do
  let ty := mkConst ``Evaluator
  declare nm ty (body start qs)
  let f := mkConst nm
  let rhs := mkApp (mkConst ``TrackPower.Window.accumulate) xs
  let pr := mkApp2 (mkConst ``TrackSlope.Priced.accumulate_eq) (mkConst `TrackSlope.Price.correct) xs
  prove (nm ++ `eq) (eq ty f rhs) pr

#print axioms accumulate_eq
end TrackSlope.Priced
