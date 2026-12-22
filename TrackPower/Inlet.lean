module
public import TrackPower.Rows
import all TrackPower.Rows
@[expose] public section


/-! Specialize the two uses of the same column table. Normalization of
this short function against the source formula takes place once per band. -/
namespace TrackPower.Window.Gen
open Lean TrackMidpoint TrackMidpoint.Build TrackSlope.Raw TrackBatch
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

structure TapeCode where
  word : N
  total : N
  bad : N

namespace TapeCode

def put (x : TapeCode) := mkApp3 (mkConst ``Tape.mk) x.word.e x.total.e x.bad.e
def nil : TapeCode := ⟨0,0,0⟩
def one (z : S) : TapeCode :=
  let v := lit (2^50)
  let a := v + z.p - z.n
  ⟨a,a,z.n-(v+z.p)+(z.p-(v+z.n))⟩

def cat (n : ℕ) (x y : TapeCode) :=
  TapeCode.mk (x.word.shl (lit (128*n)) + y.word) (x.total+y.total) (x.bad+y.bad)

def small (f : ℕ → S) : ℕ → ℕ → TapeCode
  | 0,i => one (f i)
  | j+1,i => cat (2^j) (small f j i) (small f j (i+2^j))

def make (f : ℕ → S) : ℕ → ℕ → ℕ → TapeCode
  | 0,_,_ => nil
  | j+1,i,n =>
    if 2^j ≤ n then cat (n-2^j) (small f j i) (make f j (i+2^j) (n-2^j))
    else make f j i n

end TapeCode

def inletBody (xs : Array Radix.Data) :=
  let w := field (mkBVar 0) ``Radix.Data.word
  let t := field (mkBVar 0) ``Radix.Data.total
  let term (j : ℕ) :=
    let x := xs.getD j ⟨0,0⟩
    let a := ((w * tagged j x.word).shr (lit (128*165))).mask 128 + lit (166*2^101)
    let b := lit (2^47*x.total) + lit (2^54)*t
    (S.mk a b).div (lit (2^47))
  ShareCommon.shareCommon' (mkLambda `x .default (mkConst ``Radix.Data)
    (TapeCode.make term 7 0 91).put)

def inlet (nm : Name) (c : Expr) (xs : Array Radix.Data) : CoreM Unit := do
  let ty := mkConst ``Inlet
  let lhs := mkConst nm
  declare nm ty (inletBody xs)
  prove (nm ++ `ok) (eq ty lhs (mkApp (mkConst ``inputTape) c)) (refl ty lhs)

def dataExpr (x : Radix.Data) := natData x.word x.total

def duetExpr (x y : Radix.Data) :=
  let ty := mkConst ``Radix.Data
  mkApp4 (mkConst ``Prod.mk [.zero,.zero]) ty ty (dataExpr x) (dataExpr y)

def feedData (c : Array Radix.Data) (p : PackedBeam) : Duet :=
  let make := inputTape (c.getD · ⟨0,0⟩)
  ((make p.re).data,(make p.im).data)

end TrackPower.Window.Gen

