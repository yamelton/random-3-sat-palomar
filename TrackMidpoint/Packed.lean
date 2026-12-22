module
public import TrackMidpoint.Build
import all TrackMidpoint.Build
@[expose] public section


/-! A common decoder for the tint and window strings. The first field of
each proposed natural number is stored in its least significant 48 bits.
All fields are verified against the original UTF-8 bytes. -/
namespace TrackMidpoint.Packed
open ThreeSat ThreeSat.Radar

def piece (z k : Nat) : Nat := Nat.land (Nat.shiftRight z (48*k)) 281474976710655
def unpack (n z : Nat) : List Nat := (List.range n).map (piece z)
def tintValue (v : Nat) : Int := (v : Int) - 10^12
def read (f : Nat → Int) (s : String) : Linear.Big :=
  Linear.tab (s.toUTF8.size/8) fun k => f (takeBits s.toUTF8 (8*k) 8 0)
def row (f : Nat → Int) (n z : Nat) : Linear.Big :=
  Linear.tab n fun k => f (piece z k)
def grid (f : Nat → Int) (n : Nat) (ws : List Nat) : Array Linear.Big :=
  (ws.map (row f n)).toArray

def Correct (n : Nat) (s : String) (z : Nat) : Prop :=
  ascii s.data = true ∧ words s = unpack n z

theorem certify (n : Nat) (cs : List Char) (z : Nat)
    (ha : ascii cs = true) (hw : wordsAux cs 7 0 = unpack n z) :
    Correct n (String.ofList cs) z := by
  change ascii (String.ofList cs).toList = true ∧
    wordsAux (String.ofList cs).toList 7 0 = unpack n z
  rw [String.toList_ofList]
  exact ⟨ha,hw⟩

theorem read_row (f : Nat → Int) {s : String} {n z : Nat} (h : Correct n s z) :
    read f s = row f n z := by
  have hn : (words s).length = n := by simp [h.2, unpack]
  have hs : s.toUTF8.size/8 = n := (words_length h.1).symm.trans hn
  rw [read,hs,row,Linear.tab,Linear.tab]
  congr 1
  funext k
  have ht := words_get h.1 k.val (hn ▸ k.isLt)
  rw [h.2,unpack,List.getElem?_map,List.getElem?_eq_getElem
    (by rw [List.length_range]; exact k.isLt),List.getElem_range,Option.map_some,
    Option.some.injEq] at ht
  rw [ht]

inductive Table (n : Nat) : List String → List Nat → Prop where
  | nil : Table n [] []
  | cons {s : String} {z : Nat} {ss : List String} {zs : List Nat} :
      Correct n s z → Table n ss zs → Table n (s::ss) (z::zs)

theorem table (f : Nat → Int) (n : Nat) (ss : List String) (ws : List Nat)
    (h : Table n ss ws) : (ss.map (read f)).toArray = grid f n ws := by
  unfold grid
  congr 1
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,read_row f h,ih]

theorem array (f : Nat → Int) (n : Nat) (ss : List String) (ws : List Nat)
    (h : Table n ss ws) : ss.toArray.map (read f) = grid f n ws := by
  rw [List.map_toArray,table f n ss ws h]

theorem at_row (f : Nat → Int) (n : Nat) (ws : List Nat) (i : Nat)
    (hi : i < ws.length) : get (grid f n ws) i = row f n ws[i] := by
  rw [Radar.get,grid,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem at_piece (f : Nat → Int) (n : Nat) (z k : Nat) (hk : k < n) :
    Linear.val (row f n z) k = f (piece z k) := by
  rw [Linear.val,row,Linear.tab,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simpa using hk),Array.getElem_ofFn]
  rfl

theorem lookup (f : Nat → Int) (n : Nat) (ws : List Nat) (i k : Nat)
    (hi : i < ws.length) (hk : k < n) :
    Linear.val (get (grid f n ws) i) k = f (piece ws[i] k) := by
  rw [at_row f n ws i hi,at_piece f n _ k hk]

open Lean TrackMidpoint.Build
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

partial def extractTint (e : Expr) (out : Array String) : CoreM (Array String) := do
  let e := e.consumeMData
  if let .letE _ _ v b _ := e then return ← extractTint (b.instantiate1 v) out
  if e.isAppOfArity `List.nil 1 then return out
  if e.isAppOfArity `List.cons 3 then
    let x := e.getAppArgs[1]!.consumeMData
    unless x.isAppOfArity `ThreeSat.Tint.unwind 1 do throwError "expected unwind"
    let .lit (.strVal s) := x.appArg!.consumeMData | throwError "expected literal"
    return ← extractTint e.appArg! (out.push s)
  throwError "unexpected tint data"

def pack (s : String) : Nat := Id.run do
  let a := s.toUTF8
  let mut z := 0
  for i in [0:a.size/8] do
    let mut v := 0
    for j in [0:8] do v := v*64 + a[i*8+j]!.toNat - 48
    z := Nat.lor z (Nat.shiftLeft v (48*i))
  return z

def propose (id : Name) (n : Nat) (s : String) : CoreM Expr := do
  let z := mkRawNatLit (pack s)
  let a := mkRawNatLit n
  let text := mkStrLit s
  let goal := mkApp3 (mkConst `TrackMidpoint.Packed.Correct) a text z
  let mut cs := lnil (mkConst `Char)
  for c in s.toList.reverse do
    cs := lcons (mkConst `Char) (mkApp (mkConst `Char.ofNat) (mkRawNatLit c.toNat)) cs
  let lhs := mkApp3 (mkConst `TrackMidpoint.wordsAux) cs (mkRawNatLit 7) (mkRawNatLit 0)
  let same := refl (ltype (mkConst `Nat)) lhs
  prove id goal (mkApp5 (mkConst `TrackMidpoint.Packed.certify) a cs z reflTrue same)
  return z

def generate (source rows sound : Name) (height width : Nat) (tinted : Bool) : CoreM Unit := do
  let t ← IO.monoMsNow
  let some (.defnInfo d) := (← getEnv).find? source | throwError "missing {source}"
  let e := if tinted then d.value else d.value.appArg!
  unless e.isAppOfArity `List.toArray 2 do throwError "expected literal array"
  let strings ← if tinted then extractTint e.appArg! #[] else Build.extract e.appArg! #[]
  unless strings.size = height do throwError "expected {height} rows, got {strings.size}"
  let n := mkRawNatLit width
  let mut h := mkApp (mkConst `TrackMidpoint.Packed.Table.nil) n
  let mut texts := lnil (mkConst `String)
  let mut zs := lnil (mkConst `Nat)
  for k in [0:strings.size] do
    let i := strings.size-1-k
    let s := strings[i]!
    let text := mkStrLit s
    let id := Name.num sound i
    let z ← propose id width s
    h := mkApp7 (mkConst `TrackMidpoint.Packed.Table.cons) n text z texts zs (mkConst id) h
    texts := lcons (mkConst `String) text texts
    zs := lcons (mkConst `Nat) z zs
  declare rows (ltype (mkConst `Nat)) zs
  let f := mkConst (if tinted then `TrackMidpoint.Packed.tintValue else `Int.ofNat)
  let lemma := if tinted then `TrackMidpoint.Packed.table else `TrackMidpoint.Packed.array
  let rhs := mkApp3 (mkConst `TrackMidpoint.Packed.grid) f n (mkConst rows)
  let ty := mkApp (mkConst `Array [.zero]) (mkConst `ThreeSat.Linear.Big)
  prove sound (eq ty (mkConst source) rhs) (mkApp5 (mkConst lemma) f n texts (mkConst rows) h)
  IO.println s!"{source} verified {height} × {width} fields in {(← IO.monoMsNow)-t} ms"
  (← IO.getStdout).flush

def tint : CoreM Unit :=
  generate `ThreeSat.Tint.shade `TrackMidpoint.tintRows `TrackMidpoint.tint_eq 81 729 true

def band (i : String) : CoreM Unit :=
  generate (Name.str `ThreeSat.Window ("input" ++ i)) (Name.str `TrackMidpoint ("rows" ++ i))
    (Name.str `TrackMidpoint ("input" ++ i ++ "_eq")) 166 91 false

end TrackMidpoint.Packed
