module
public import Lean
@[expose] public section


/-! Adaptive rational rectangles for the Jensen remainder. Each certificate
permits subdivision to a specified depth. A rectangle is closed as soon as
the integer bound succeeds, or after all four children are closed. -/
namespace Bypass21.Grid
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

def quick (x y k : Nat) :=
  let m := Nat.add k 1
  let n := Nat.add k 2
  bif Nat.beq x y then Nat.div (Nat.mul (Nat.mul m n) (Nat.pow x k)) 2
  else
    let d := Nat.add (Nat.sub y x) (Nat.sub x y)
    let w := Nat.add (Nat.pow y n) (Nat.mul m (Nat.pow x n))
    let t := Nat.mul (Nat.mul n (Nat.pow x m)) y
    Nat.div (Nat.sub w t) (Nat.pow d 2)

def xg (n i : Nat) := Nat.sub (Nat.pow n 6) (Nat.pow i 6)
def yg (n j : Nat) := Nat.sub (Nat.pow n 6) (Nat.pow (Nat.mul n j) 3)
def scale : Nat := 1000000000

def check (k l q n i j : Nat) :=
  let a := Nat.add i 1
  let u := Nat.pow a 2
  let v := Nat.mul n (Nat.add j 1)
  let s := Nat.add (Nat.add (Nat.pow u 2) (Nat.mul u v)) (Nat.pow v 2)
  let x := xg n i
  let w := quick x (yg n j) k
  let t := Nat.mul (Nat.mul (Nat.pow a 5) (Nat.pow s 2)) (Nat.mul w (Nat.pow x l))
  let r := Nat.pow n (Nat.add 11 (Nat.mul 6 (Nat.add k l)))
  Nat.ble (Nat.mul t scale) (Nat.mul (Nat.mul q (Nat.add u (Nat.mul 2 v))) r)

def walk (k l q : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Nat → Bool) (check k l q)
    (fun _ f n i j =>
      let N := Nat.mul 2 n
      let I := Nat.mul 2 i
      let J := Nat.mul 2 j
      check k l q n i j ||
        (f N I J && f N I (Nat.add J 1) &&
          f N (Nat.add I 1) J && f N (Nat.add I 1) (Nat.add J 1)))

def certified (depth k l q : Nat) := walk k l q depth 1 0 0

end Bypass21.Grid
