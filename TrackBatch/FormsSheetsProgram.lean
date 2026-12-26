module
public import TrackBatch.FormsGenerator
import all TrackBatch.FormsGenerator
@[expose] public section


/-! Specialize the fixed 91-coordinate sheet calculation once per
radius vector. The resulting program is checked on arbitrary beams
and arbitrary proposed sheets before use on the dataset. -/
namespace TrackBatch.Forms.Scale
open TrackMidpoint

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Op := Nat → Nat → Nat
abbrev Code := Op → Op → Op → Op → Op → Op → Nat → Nat → Nat

def readPart (q : Nat) (sub down band : Op) (e m i : Nat) :=
  bif Nat.beq q 0 then band (down e (Nat.mul 128 i)) (2^128-1)
  else sub (2^48) (band (down m (Nat.mul 128 i)) (2^128-1))

def fromBack (add up : Op) (t : Nat → Nat) (n : Nat) :=
  Nat.rec (motive:=fun _ => Nat) 0 (fun k z => add (t (Nat.sub 90 k)) (up z 160)) n

def beamCode (r : Nat → Nat) (q : Nat) : Code := fun add mul sub up down band e m =>
  fromBack add up (fun i =>
    sub (add Y (mul (readPart q sub down band e m i) (r i))) (Nat.mul X (r i))) 91

def loaded (c : Code) (a : PackedBeam) (_ : Nat) :=
  c Nat.add Nat.mul Nat.sub Nat.shiftLeft Nat.shiftRight Nat.land a.re.word a.im.word

private theorem readPart_eq (q : Nat) (a : PackedBeam) (i : Nat) (hq : q ≤ 1) :
    readPart q Nat.sub Nat.shiftRight Nat.land a.re.word a.im.word i =
      left a (Nat.add (Nat.mul 2 i) q) := by
  have hm : Nat.mod (Nat.add (Nat.mul 2 i) q) 2 = q := by
    change (2*i+q)%2 = q
    omega
  have hd : Nat.div (Nat.add (Nat.mul 2 i) q) 2 = i := by
    change (2*i+q)/2 = i
    omega
  rw [left,hm,hd]
  rfl

private theorem fromBack_eq (t : Nat → Nat) (n : Nat) (hn : n ≤ 91) :
    fromBack Nat.add Nat.shiftLeft t n =
      Radix.forward 160 n (fun j => t (91-n+j)) := by
  induction n with
  | zero => simp [fromBack,Radix.forward]
  | succ n ih =>
    change t (90-n) + (fromBack Nat.add Nat.shiftLeft t n <<< 160) = _
    rw [ih (by omega),Lanes.split,Nat.shiftLeft_eq,Nat.add_zero,show 91-(n+1)=90-n by omega]
    have he : (fun i => t (90-n+(i+1))) = (fun i => t (91-n+i)) := by
      funext i
      congr 1
      omega
    rw [he]
    rfl

theorem code_eq (r : Nat → Nat) (q : Nat) (c : Code)
    (hq : Nat.ble q 1 = true) (h : c = beamCode r q) :
    loaded c = fun a _ => rightWord r a q := by
  subst c
  funext a _
  unfold loaded beamCode
  rw [fromBack_eq _ 91 (by decide),right_eq]
  apply Lanes.forward_congr
  intro i _
  simp only [Nat.sub_self,Nat.zero_add,readPart_eq q a i (Nat.le_of_ble_eq_true hq)]
  rfl

def checkedHalf (f : PackedBeam → Nat → Nat) (a : PackedBeam) (w i q : Nat) :=
  let t := Reblock.part 80 (Nat.mul 182 i) 182 w
  Nat.beq (Nat.add (half q t) (Lanes.tiles 160 91 (Nat.sub L bias)))
    (parallel (left a i) (f a w))

def pairCheck (g h : PackedBeam → Nat → Nat) (a : PackedBeam) (w : Nat) :=
  Nat.beq (Lanes.pick 80 1820 0 43 w) w &&
    Nat.rec (motive:=fun _ => Bool) true (fun i z =>
      checkedHalf g a w i 0 && checkedHalf h a w i 1 && z) 10

theorem pair_eq (r : Nat → Nat) (g h : PackedBeam → Nat → Nat)
    (hg : g = fun a _ => rightWord r a 0) (hh : h = fun a _ => rightWord r a 1) :
    pairCheck g h = check r := by
  subst g h
  rfl

noncomputable def testWith (g : PackedBeam → Nat → Bool) (ys : List Cell) :=
  List.rec (motive:=fun _ => Nat → List PackedBeam → Bool)
    (fun _ _ => true)
    (fun t _ tail i bs => List.casesOn bs false fun a xs =>
      Nat.beq t.1 i && g a t.2 && tail (Nat.add i 1) xs) ys

theorem verifyProgram (r : Nat → Nat) (i n : Nat) (bs : List PackedBeam) (ys : List Cell)
    (g : PackedBeam → Nat → Bool) (hg : g = check r)
    (hl : ys.length = n) (h : testWith g ys i bs = true) : Segment r i n bs ys := by
  subst g
  exact checked r i n bs ys hl h

end TrackBatch.Forms.Scale

namespace TrackBatch.Forms.Generation.Sheets
open Lean Index.Build TrackPower Scale
open TrackMidpoint (PackedBeam)

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def program (tag : String) := candidates tag ++ `sheet

def column (rad : Nat → Nat) (q : Nat) := Id.run do
  let add := mkApp2 (mkBVar 7)
  let mul := mkApp2 (mkBVar 6)
  let sub := mkApp2 (mkBVar 5)
  let up := mkApp2 (mkBVar 4)
  let down := mkApp2 (mkBVar 3)
  let band := mkApp2 (mkBVar 2)
  let mut z := nat 0
  for i in [:91] do
    let j := 90-i
    let w := if q == 0 then mkBVar 1 else mkBVar 0
    let h := band (down w (nat (128*j))) (nat (2^128-1))
    let x := if q == 0 then h else sub (nat (2^48)) h
    let y := sub (add (nat Y) (mul x (nat (rad j)))) (nat (X*rad j))
    z := add y (up z (nat 160))
  z := mkLambda `e .default nTy (mkLambda `m .default nTy z)
  for n in #[`band,`down,`up,`sub,`mul,`add] do
    z := mkLambda n .default (mkConst ``Scale.Op) z
  return z

def buildHalf (tag : String) (rad : Nat → Nat) (r : Expr) (q : Nat) : CoreM Value := do
  let name := Name.num (program tag) q
  let ty := mkConst ``Scale.Code
  let code := mkConst name
  define name ty (column rad q)
  let raw := mkApp2 (mkConst ``Scale.beamCode) r (nat q)
  let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty code raw
  prove (name ++ `ok) goal (refl ty code)
  let proof := mkApp5 (mkConst ``Scale.code_eq) r (nat q) code trueRefl (mkConst (name ++ `ok))
  return ⟨mkApp (mkConst ``Scale.loaded) code,proof⟩

def specialize (tag : String) (rad : Nat → Nat) (r : Expr) : CoreM Unit := do
  let t ← IO.monoMsNow
  let p ← buildHalf tag rad r 0
  let q ← buildHalf tag rad r 1
  let name := program tag
  let ty := Expr.forallE .anonymous (mkConst ``PackedBeam) (natTo (mkConst ``Bool)) .default
  define name ty (mkApp2 (mkConst ``Scale.pairCheck) p.data q.data)
  let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst name) (mkApp (mkConst ``Scale.check) r)
  prove (name ++ `ok) goal (mkApp5 (mkConst ``Scale.pair_eq) r p.data q.data p.proof q.proof)
  IO.println s!"window {tag} sheet program checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def block (tag : String) (rad : Expr) (bs : Expr) (i : Nat) (terms : Array Nat) : CoreM Value := do
  let name := Name.num (partName tag) i
  let s := nat (i*200)
  let n := nat terms.size
  let ys := mkConst name
  let f := mkApp4 (mkConst ``Scale.Segment) rad s n bs
  let g := program tag
  let pf := mkAppN (mkConst ``Scale.verifyProgram) #[rad,s,n,bs,ys,mkConst g,
    mkConst (g ++ `ok),refl nTy n,trueRefl]
  certified name rowTy f (cells (i*200) terms) pf

def sheets (tag : String) (s : Nat) (rad : Nat → Nat) (radExpr := mkConst (radName tag)) : CoreM Unit := do
  let s ← priceWidth tag s
  let t ← IO.monoMsNow
  specialize tag rad radExpr
  let rows ← rearRows s
  let v := radii rad
  let root := TrackMidpoint.Build.packGroups true
  let mut blocks ← readDefinition root
  let mut out := #[]
  for i in [0:(s+199)/200] do
    let lo := 200*i
    let hi := min s (lo+200)
    let terms := (rows.extract lo hi).map fun (e,m) => sheet v e m
    let bs := blocks.appFn!.appArg!
    let ys ← block tag radExpr bs i terms
    out := out.push (bs,ys,blocks.appArg!)
    blocks := blocks.appArg!
    if i == 0 || i%5 == 4 then
      IO.println s!"window {tag} {hi}/{s} sheets in {(← IO.monoMsNow)-t} ms"
      (← IO.getStdout).flush
  let mut ys := nil rowTy
  let mut proof := trueRefl
  for i in [:out.size] do
    let k := out.size-1-i
    let lo := k*200
    let n := min 200 (s-lo)
    let some (bs,xs,tail) := out[k]? | throwError "incomplete sheet data"
    proof := if i == 0 then
        mkApp7 (mkConst ``Scale.last) radExpr (nat lo) (nat n) bs xs.data tail xs.proof
      else mkAppN (mkConst ``Scale.step) #[radExpr,nat lo,nat n,nat (s-lo-n),bs,xs.data,tail,ys,
        xs.proof,refl nTy (nat n),proof]
    ys := cons rowTy xs.data ys
  let spec := mkApp4 (mkConst ``Scale.Groups) radExpr (nat 0) (nat s) (mkConst root)
  let _ ← certified (partName tag) partsTy spec ys proof
  IO.println s!"window {tag} {s} sheets checked in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

end TrackBatch.Forms.Generation.Sheets
