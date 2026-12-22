module
public import TrackPower.MixGen
import all TrackPower.MixGen
public import TrackPower.Tally
import all TrackPower.Tally
public import TrackPower.Check
import all TrackPower.Check
public import TrackMidpoint.FrontColumns
import all TrackMidpoint.FrontColumns
@[expose] public section


namespace TrackPower.Window.Gen
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackBatch
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def fieldsFor (nm : Name) : Array Name :=
  #[nm ++ `vp,nm ++ `vn,nm ++ `a2,nm ++ `b2,nm ++ `e2]

def countAll (id : String) (b : Band) (pilot := 0) : CoreM Unit := do
  let t ← IO.monoMsNow
  let nm := nameFor id
  let n := if pilot == 0 then b.r else pilot
  let xs ← loadBags nm n
  let g (f : Bag → Nat) := xs.foldl (fun s v => s + f v) 0
  let labels := fieldsFor nm
  for x in #[g Bag.vp,g Bag.vn,g Bag.a2,g Bag.b2,g Bag.e2], label in labels do
    declare label (mkConst ``Nat) (mkRawNatLit x)
  let args := #[mkRawNatLit n,mkConst (nm ++ `bags)] ++ labels.map mkConst
  let bit := mkAppN (mkConst ``countFields) args
  prove (nm ++ `counted) (eq (mkConst ``Bool) bit (mkConst ``Bool.true)) reflTrue
  IO.println s!"{nm}: checked five sums of {n} entries in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

theorem pricesOK (b : Band) (F : Phase.Table) (x : ℕ → Bag) (w : Words)
    (h : Span b F x 0 b.r) (hw : w = fun i => (x i).q) :
    PricesOK (view b F).prices b.r b.s (fun i j => Dense.digit 32 (w i) j) := by
  subst w
  exact h.prices

theorem dualOK (b : Band) (F : Phase.Table) (x : ℕ → Bag) (t : ℕ → Duet) (z : Mat)
    (h : Span b F x 0 b.r)
    (hd : (Nat.ble 1 b.r && Nat.ble b.r 2600 && Nat.ble b.s 11200) = true)
    (ht : MixOK b.r (decoded b.s x) t) (hz : FinalOK frontColumns b.r t z) :
    DualOK (view b F).dual z := by
  simp only [Bool.and_eq_true,Nat.ble_eq] at hd
  exact h.finish front_columns hd.1.1 hd.1.2 hd.2 ht hz

def close (id : String) : CoreM Unit := do
  let nm := nameFor id
  let args := spanArgs id
  let rows := mkConst (nm ++ `covered)
  let v := mkApp2 (mkConst ``view) (axis id) (phaseFor id)
  let w := mkConst (nm ++ `prices)
  let z := mkConst (nm ++ `dual)
  let t := mkConst (nm ++ `tapes)
  let nat := mkConst ``Nat
  let i := mkBVar 1
  let j := mkBVar 0
  let f := mkLambda `i .default nat <| mkLambda `j .default nat <|
    mkApp3 (mkConst ``Dense.digit) (mkRawNatLit 32) (mkApp w i) j
  let ptr := mkApp (mkConst ``Slope.Result.prices) v
  let pt := mkApp4 (mkConst ``PricesOK) ptr
    (mkApp (mkConst ``Band.r) (axis id)) (mkApp (mkConst ``Band.s) (axis id)) f
  prove (nm ++ `prices_ok) pt (mkAppN (mkConst ``pricesOK)
    (args ++ #[w,rows,refl (mkConst ``Words) w]))
  let totals := (fieldsFor nm).map mkConst
  let st := mkAppN (mkConst ``TotalsOK) (#[mkApp (mkConst ``Slope.Result.sum) v] ++ totals)
  prove (nm ++ `totals_ok) st (mkAppN (mkConst ``Span.tally)
    (args ++ totals ++ #[rows,mkConst (nm ++ `counted)]))
  let dt := mkApp2 (mkConst ``DualOK) (mkApp (mkConst ``Slope.Result.dual) v) z
  prove (nm ++ `dual_ok) dt (mkAppN (mkConst ``dualOK)
    (args ++ #[t,z,rows,reflTrue,mkConst (nm ++ `mix_ok),mkConst (nm ++ `final_ok)]))

end TrackPower.Window.Gen
