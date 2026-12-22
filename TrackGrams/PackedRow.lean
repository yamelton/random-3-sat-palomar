module
public import Std
@[expose] public section


/- The signed endpoints are stored with an additive bias. All arithmetic
   is exact natural-number arithmetic. No machine-word overflow assumptions. -/
namespace TrackGrams

def digit (p i : Nat) := Nat.land (Nat.shiftRight p (Nat.mul 640 i)) (2^640-1)
def bias640 : Nat := 2^639

structure PackedRow where
  rl : Nat
  rh : Nat
  il : Nat
  ih : Nat
  ls : Nat
  hs : Nat

def packedStart : PackedRow :=
  let r := Nat.add bias640 (Nat.pow 2 384)
  ⟨r,r,bias640,bias640,0,0⟩

/-- Mesh denominator `8*m` and frequency `j`. The real offsets
    d−b−j and d−b+j are independent of the order h. -/
def packedNext (m n j h : Nat) (s : PackedRow) : PackedRow :=
  let mesh := Nat.mul 8 m
  let e := Nat.mul (Nat.mul 4 m) n
  let a := Nat.mul mesh h
  let d := Nat.add mesh a
  let p := Nat.sub a e
  let z := Nat.sub e a
  let u := Nat.shiftLeft (Nat.add mesh e) 639
  let v := Nat.shiftLeft j 639
  let t := Nat.add u v
  let δ := Nat.sub d 1
  let rl := Nat.div
    (Nat.sub (Nat.add (Nat.add (Nat.mul p s.rl) (Nat.mul j s.il)) u)
      (Nat.add (Nat.mul z s.rh) v)) d
  let rh := Nat.div
    (Nat.sub (Nat.add (Nat.add (Nat.mul p s.rh) (Nat.mul j s.ih)) (Nat.add u δ))
      (Nat.add (Nat.mul z s.rl) v)) d
  let il := Nat.div
    (Nat.sub (Nat.add (Nat.mul p s.il) t)
      (Nat.add (Nat.mul z s.ih) (Nat.mul j s.rh))) d
  let ih := Nat.div
    (Nat.sub (Nat.add (Nat.mul p s.ih) (Nat.add t δ))
      (Nat.add (Nat.mul z s.il) (Nat.mul j s.rl))) d
  let bits := Nat.mul 640 h
  ⟨rl,rh,il,ih,Nat.add s.ls (Nat.shiftLeft rl bits),Nat.add s.hs (Nat.shiftLeft rh bits)⟩

def packedEval (m n j h : Nat) : PackedRow :=
  Nat.rec (motive:=fun _ => PackedRow) packedStart (packedNext m n j) h

def loPack (n j : Nat) := (packedEval 1 n j 256).ls
def hiPack (n j : Nat) := (packedEval 1 n j 256).hs
def imLo (n j : Nat) := (packedEval 1 n j 256).il
def imHi (n j : Nat) := (packedEval 1 n j 256).ih

end TrackGrams
