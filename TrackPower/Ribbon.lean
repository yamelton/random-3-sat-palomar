module
public import TrackPower.Stream
import all TrackPower.Stream
public import TrackMidpoint.EnergyBuild
import all TrackMidpoint.EnergyBuild
@[expose] public section


/-! Each block certifies an exact interval of the grid. The final join
checks adjacent endpoints and uses ordinary transitivity of equality. -/
namespace TrackPower.Signal
open ThreeSat Packet Radar Enclosure TrackMidpoint TrackBatch
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

theorem restore (a neg b : Bool) (p : Painter) (f : Rays) (g : Phases) (fee : Cost) (i n : ℕ)
    (h : Checked (stream a neg b p f g fee) i n) : Checked (probe a neg b p f g fee) i n := by
  intro k hk hu
  rw [← stream_eq]
  exact h k hk hu

private theorem charge_mono (ok : Bool) (x y limit : Nat) (he : x ≤ y)
    (h : (ok && Nat.ble y limit) = true) : (ok && Nat.ble x limit) = true := by
  simp only [Bool.and_eq_true,Nat.ble_eq] at h ⊢
  exact ⟨h.1,he.trans h.2⟩

/-- An upper bound on the same charge suffices for the original
pointwise certificate. All other checks are unchanged. -/
theorem restore_bound (a neg b : Bool) (p : Painter) (f : Rays) (g : Phases) (fee alt : Cost)
    (i n : ℕ) (he : Energy.Majorizes fee alt)
    (h : Checked (stream a neg b p f g alt) i n) : Checked (probe a neg b p f g fee) i n := by
  refine restore a neg b p f g fee i n ?_
  intro k hk hu
  let w := base b k
  let z := rotate g w
  have hm := he (pack (render p neg w)) (bankH (illum f w)) (bankR z) (bankI z)
    (word 0 (anchor a w))
  unfold stream at *
  exact charge_mono _ _ _ _ hm (h k hk hu)

theorem append (p : ℕ → Bool) (start n m : ℕ)
    (x : Checked p start n) (y : Checked p (start+n) m) : Checked p start (n+m) := by
  intro k hk hu
  by_cases h : k < start+n
  · exact x k hk h
  · exact y k (by omega) (by omega)

namespace Emit
open Lean Make

def ribbon (key : Name) (a neg b : Bool) (start len : Nat) : CoreM Unit := do
  let nm := group a ++ key
  let n := mkRawNatLit start
  let m := mkRawNatLit len
  let args := (sample a neg b).getAppArgs
  let bound := Energy.Generate.root (!a)
  let inputs := if b then args.set! 6 (mkConst bound) else args
  let p := mkAppN (mkConst ``stream) inputs
  proveRange (nm ++ `run) p start len 1
  let ty := mkApp3 (mkConst ``Checked) (sample a neg b) n m
  let h := if b then
      mkAppN (mkConst ``restore_bound) (args ++
        #[mkConst bound,n,m,mkConst (bound ++ `ok),mkConst (nm ++ `run)])
    else mkAppN (mkConst ``restore) (args ++ #[n,m,mkConst (nm ++ `run)])
  addDecl (.thmDecl {name:=nm,levelParams:=[],type:=ty,value:=h})

def connect (a : Bool) (chunks len : Nat) : CoreM Unit := do
  let p := sample a false true
  let z := mkRawNatLit 0
  let mut h := mkApp2 (mkConst ``TrackPower.nil) p z
  for i in [0:chunks] do
    let block := mkConst (group a ++ (Name.mkSimple s!"high{i}"))
    h := mkApp6 (mkConst ``TrackPower.Signal.append) p z (mkRawNatLit (i*len))
      (mkRawNatLit len) h block
  let ty := mkApp3 (mkConst ``Checked) p z (mkRawNatLit (chunks*len))
  addDecl (.thmDecl {name:=group a ++ `hi,levelParams:=[],type:=ty,value:=h})

end Emit
end TrackPower.Signal

