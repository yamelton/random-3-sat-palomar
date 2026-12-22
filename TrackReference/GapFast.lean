module
public import TrackReference.Scatter
import all TrackReference.Scatter
public import TrackReference.Proposals
import all TrackReference.Proposals
@[expose] public section


namespace TrackReference.Gap
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def D : ℕ := 2^154
def S : ℕ := 2^130

def roundNat (u v : ℕ) :=
  let a := Nat.mul u (Nat.sub D v)
  Nat.sub S (Nat.div (Nat.mul S a) (Nat.add a (Nat.mul D v)))

theorem rounded_eq (u v : ℕ) (hv : v ≤ D) :
    Residual.rounded den square u v = (roundNat u v:ℤ) := by
  let a := u*(D-v)
  have he : S*a/(a+D*v) ≤ S := by
    apply Nat.div_le_of_le_mul
    rw [mul_comm _ S]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  change Residual.rounded den square u v = ((S-S*a/(a+D*v):ℕ):ℤ)
  rw [Int.natCast_sub he,Int.natCast_ediv,Int.natCast_mul,Int.natCast_add,
    Int.natCast_mul]
  rw [Int.natCast_mul,Int.natCast_sub hv]
  rfl

def natural (Q R : Atoms) : Rule :=
  Q.flatMap fun p => R.map fun q =>
    (Int.ofNat (roundNat p.1 q.1),Int.ofNat (Nat.mul p.2 q.2))

def safe (R : Atoms) := R.all (fun p => Nat.ble p.1 D)

theorem natural_eq (Q R : Atoms) (h : safe R = true) :
    pairs (singles Q) (singles R) = natural Q R := by
  simp only [pairs,singles,List.flatMap_map,List.map_map,Function.comp_def,natural]
  apply congrArg (fun f => Q.flatMap f)
  funext p
  apply List.map_congr_left
  intro q hq
  have hh : q.1 ≤ D := Nat.ble_eq.mp (List.all_eq_true.mp h q hq)
  rw [rounded_eq _ _ hh]
  rfl

def compressed (A : Atoms) (i n : ℕ) :=
  Cell.scatter square 42 46 (natural ((A.drop i).take n) A)

theorem compressed_eq (Q : Rule) (A : Atoms) (hQ : Q = singles A)
    (hs : safe A = true) (i n : ℕ) (b : List ℕ)
    (hb : compressed A i n = b) : block Q i n = b := by
  rw [← hb,block,compressed,Cell.scatter_eq,hQ]
  have h : ((singles A).drop i).take n = singles ((A.drop i).take n) := by
    simp [singles]
  rw [h,natural_eq _ _ hs]

end TrackReference.Gap

namespace TrackReference.FastGap
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def atomType := mkApp2 (mkConst `Prod [.zero,.zero]) (mkConst `Nat) (mkConst `Nat)
def atomsLiteral (A : Rule) :=
  A.foldr (fun p t =>
    let pair := mkApp4 (mkConst `Prod.mk [.zero,.zero]) (mkConst `Nat) (mkConst `Nat)
      (mkRawNatLit p.1.toNat) (mkRawNatLit p.2.toNat)
    mkApp3 (mkConst `List.cons [.zero]) atomType pair t)
    (mkApp (mkConst `List.nil [.zero]) atomType)

def setup (name : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let key := name ++ `data
  addDecl (.defnDecl {
    name:=key, levelParams:=[], type:=mkConst `ThreeSat.Reference.Atoms,
    value:=atomsLiteral coarse,hints:=.regular 1,safety:=.safe})
  let A := mkConst key
  let Q := mkConst `ThreeSat.Reference.coarse
  let rule := mkConst `ThreeSat.Quadrature.Rule
  let out := mkApp (mkConst `ThreeSat.Reference.singles) A
  addDecl (.thmDecl {
    name:=name ++ `literal,levelParams:=[],type:=Proposals.eq rule Q out,
    value:=Proposals.refl rule Q})
  let e := mkApp (mkConst `TrackReference.Gap.safe) A
  let l := mkConst `Bool
  let r := mkConst `Bool.true
  addDecl (.thmDecl {
    name:=name ++ `safe,levelParams:=[],type:=Proposals.eq l e r,value:=Proposals.refl l r})
  Proposals.log name 0 498 t h

def certify (basis name : Name) (batch : Nat) (start := 0) (stop := 498) : CoreM Unit := do
  let Q := mkConst `ThreeSat.Reference.coarse
  let A := mkConst (basis ++ `data)
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let mut i := start
  let mut s := Array.replicate 47 0
  let mut witness := mkApp (mkConst `TrackReference.Gap.init) Q
  for _ in [0:stop] do
    if i ≥ stop then break
    let j := min batch (stop-i)
    let ix := mkRawNatLit i
    let stepLen := mkRawNatLit j
    let key := Name.num name i
    let v := Proposals.vector square 42 46
      (Proposals.gapData ((coarse.drop i).take j) coarse)
    let values := Proposals.lit v
    let expr := mkApp3 (mkConst `TrackReference.Gap.compressed) A ix stepLen
    let part ← Proposals.verify key expr v
    let row := mkApp8 (mkConst `TrackReference.Gap.compressed_eq)
      Q A (mkConst (basis ++ `literal)) (mkConst (basis ++ `safe)) ix stepLen values part
    witness := mkApp7 (mkConst `TrackReference.Gap.step)
      Q ix stepLen (Proposals.lit s) values witness row
    i := i+j
    s := Proposals.add s v
    if start == 0 && ((i/batch)%16 == 0 || i == stop) then
      let left := mkApp2 (mkConst `TrackReference.Gap.rows) Q (mkRawNatLit i)
      let right := Proposals.lit s
      let memo := Name.num name i ++ `subtotal
      addDecl (.thmDecl {name:=memo,levelParams:=[],type:=Proposals.eq Proposals.listTy left right,value:=witness})
      witness := mkConst memo
      Proposals.log name i stop t h
    else if i == stop then Proposals.log name i stop t h
  if start == 0 && stop == 498 then
    let d := mkConst `ThreeSat.Reference.square
    let l := mkApp3 (mkConst `ThreeSat.Residual.gaps) (mkConst `ThreeSat.Reference.den) d Q
    let expr := mkApp4 (mkConst `TrackReference.Cell.summary) d (mkRawNatLit 42) (mkRawNatLit 46) l
    let n := mkRawNatLit stop
    let v := Proposals.lit s
    let proof := mkApp5 (mkConst `TrackReference.Gap.complete)
      Q n v witness (Proposals.refl (mkConst `Nat) n)
    addDecl (.thmDecl {name:=name,levelParams:=[],type:=Proposals.eq Proposals.listTy expr v,value:=proof})

end TrackReference.FastGap
