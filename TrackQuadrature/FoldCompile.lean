module
public import TrackQuadrature.Fold
import all TrackQuadrature.Fold
public import TrackQuadrature.PackLit
import all TrackQuadrature.PackLit
@[expose] public section


namespace TrackQuadrature.Kernel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def unrollRow : List B → Expr → WA
  | [],_ => ⟨⟨0,0⟩,⟨0,0⟩⟩
  | b::bs,v =>
    let mass : WB := ⟨w b.l,w b.h⟩
    let a := WA.from (mkApp (mkConst ``angleHead) v)
    let tail := unrollRow bs (mkApp (mkConst ``angleTail) v)
    (WA.mass mass a).plus tail

def dotType := mkForall `v .default (listType (mkConst ``A)) (mkConst ``A)
def pairType := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) dotType
def pair (n f : Expr) := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) dotType n f

def compileRow (ns : Name) (m : List B) : CoreM Unit := do
  let body := (unrollRow m (mkBVar 0)).toExpr
  let lam := mkLambda `v .default (listType (mkConst ``A)) body
  let raw := ns ++ `primitive
  let row := list ``B (m.map bE)
  let k := nat m.length
  putDef raw dotType lam
  prove (raw ++ `ok) (eqT dotType (mkApp2 (mkConst ``dotN) k row) (mkConst raw))
    (refl dotType (mkConst raw))
  putDef ns dotType (mkApp3 (mkConst ``staticDot) row k (mkConst raw))
  let len := refl (mkConst ``Nat) k
  prove (ns ++ `ok) (eqT dotType (mkApp (mkConst ``dot) row) (mkConst ns))
    (mkApp5 (mkConst ``static_ok) row k (mkConst raw) len (mkConst (raw ++ `ok)))

def compileRows (ns : Name) (ms : List Mode) : CoreM Unit := timed ns do
  let mut fs := nilE pairType
  let mut modes := nilE (mkConst ``Mode)
  let mut pr := refl (listType pairType) fs
  for m in ms.reverse do
    let row := Name.num ns m.n
    compileRow row m.mass
    let t := mkAppN (mkConst ``rowFns_cons) #[nat m.n,list ``B (m.mass.map bE),modes,
      mkConst row,fs,mkConst (row ++ `ok),pr]
    pr := t
    modes := consE (mkConst ``Mode) (modeE m) modes
    fs := consE pairType (pair (nat m.n) (mkConst row)) fs
  putDef ns (listType pairType) fs
  prove (ns ++ `ok) (eqT (listType pairType) (mkApp (mkConst ``rowFns) modes) (mkConst ns)) pr

def probeDot (ns : Name) (d : Data) (n j : ℕ) : CoreM Unit := do
  let ms := modesFor d.hdr.ms n
  let v := angles d.hdr.ms j
  let a := list ``A (v.map aE)
  compileRows ns ms
  let xs := ms.map fun m => dot m.mass v
  for raw in [true,false] do
    let ts := ms.map fun m =>
      let row := Name.num ns m.n
      mkApp (mkConst (if raw then row ++ `primitive else row)) a
    lit (ns ++ (if raw then `raw else `checked)) (listType (mkConst ``A))
      (list ``A ts) (list ``A (xs.map aE))

end TrackQuadrature.Kernel
