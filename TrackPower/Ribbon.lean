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

/-- Evaluate the value test and the transform at the same sample.
Reconstructing the input from its projections gives both programs the
same power expressions. The two projections below are independent of
any sharing done by the kernel. -/
def joint (a neg b : Bool) (p : Painter) (f : Rays) (g : Phases) (fee : Cost) (r : Rule)
    (k : ℕ) :=
  let w := base b k
  r w.c.p w.c.n w.e && streamAt a neg p f g fee ⟨⟨w.c.p,w.c.n⟩,w.e⟩

theorem values_checked (a neg b : Bool) (p : Painter) (f : Rays) (g : Phases) (fee : Cost)
    (r : Rule) (i n : ℕ) (h : Checked (joint a neg b p f g fee r) i n) :
    Checked (TrackPower.run r b) i n := by
  intro k hk hu
  exact (Bool.and_eq_true_iff.mp (h k hk hu)).1

theorem stream_checked (a neg b : Bool) (p : Painter) (f : Rays) (g : Phases) (fee : Cost)
    (r : Rule) (i n : ℕ) (h : Checked (joint a neg b p f g fee r) i n) :
    Checked (stream a neg b p f g fee) i n := by
  intro k hk hu
  exact (Bool.and_eq_true_iff.mp (h k hk hu)).2

namespace Emit
open Lean Make

def ribbon (key : Name) (a neg b : Bool) (start len : Nat) : CoreM Unit := do
  let nm := group a ++ key
  let n := mkRawNatLit start
  let m := mkRawNatLit len
  let args := (sample a neg b).getAppArgs
  let bound := Energy.Generate.root (!a)
  let inputs := if b then args.set! 6 (mkConst bound) else args
  let both := inputs.push (mkConst (nameFn a neg))
  let p := mkAppN (mkConst ``joint) both
  proveRange (nm ++ `run) p start len 1
  let checks := both ++ #[n,m,mkConst (nm ++ `run)]
  let vals := mkAppN (mkConst ``values_checked) checks
  let valType := mkApp3 (mkConst ``Checked) (predicate a neg b) n m
  addDecl (.thmDecl {name:=tag a ++ key,levelParams:=[],type:=valType,value:=vals})
  let rows := mkAppN (mkConst ``stream_checked) checks
  let ty := mkApp3 (mkConst ``Checked) (sample a neg b) n m
  let h := if b then
      mkAppN (mkConst ``restore_bound) (args ++ #[mkConst bound,n,m,mkConst (bound ++ `ok),rows])
    else mkAppN (mkConst ``restore) (args ++ #[n,m,rows])
  addDecl (.thmDecl {name:=nm,levelParams:=[],type:=ty,value:=h})

def connectBlocks (ns : Name) (p : Expr) (chunks len : Nat) : CoreM Unit := do
  let z := mkRawNatLit 0
  let mut h := mkApp2 (mkConst ``TrackPower.nil) p z
  for i in [0:chunks] do
    let block := mkConst (ns ++ (Name.mkSimple s!"high{i}"))
    h := mkApp6 (mkConst ``TrackPower.Signal.append) p z (mkRawNatLit (i*len))
      (mkRawNatLit len) h block
  let ty := mkApp3 (mkConst ``Checked) p z (mkRawNatLit (chunks*len))
  addDecl (.thmDecl {name:=ns ++ `hi,levelParams:=[],type:=ty,value:=h})

def connect (a : Bool) (chunks len : Nat) : CoreM Unit := do
  connectBlocks (group a) (sample a false true) chunks len
  connectBlocks (tag a) (predicate a false true) chunks len

end Emit
end TrackPower.Signal

