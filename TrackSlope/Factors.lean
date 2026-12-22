module
public import TrackSlope.Ball
import all TrackSlope.Ball
public import TrackTint.Matrix
import all TrackTint.Matrix
public import TrackTint.Level
import all TrackTint.Level
@[expose] public section


/-! Two packed factors for the 851969 upper exponential values. Their
rounding is verified over the full Cartesian product, against the
original integer exponential and ball multiplication. -/
namespace TrackSlope
open ThreeSat ThreeSat.Enclosure TrackStability TrackPower TrackTint
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def factor (z i : ℕ) :=
  let p := slice 448 z i
  B.mk (.pos (Nat.shiftRight p 128)) (Nat.land p (2^128-1))

def checkFactor (f : ℕ → B) (z i : ℕ) :=
  let x := f i
  let y := factor z i
  Nat.beq (y.c.p+x.c.n) x.c.p && Nat.beq y.e x.e

theorem factor_eq {f : ℕ → B} {z i : ℕ} (h : checkFactor f z i = true) :
    (factor z i).val = (f i).val := by
  simp only [checkFactor,Bool.and_eq_true,Nat.beq_eq] at h
  have hn : (factor z i).c.n = 0 := rfl
  simp only [B.val,Z.val,h.2,hn]
  congr 1
  omega

def expErr (i : ℕ) := Nat.add 1 (Nat.sub 1 (Nat.add (Nat.sub i offset) (Nat.sub offset i)))

def estimate (a b i j : ℕ) : Up :=
  let x := slice 176 a i
  let y := slice 176 b j
  ⟨Nat.add (Nat.shiftRight (Nat.mul x y) 204) 1,
   expErr (Nat.add (Nat.mul i 1024) j)⟩

def stepExp (a b k : ℕ) := estimate a b (Nat.div k 1024) (Nat.mod k 1024)

def checkProduct (x y a b i j : ℕ) :=
  testUp ((factor x i).mul (factor y j)) (estimate a b i j)

theorem estimate_eq {x y a b : ℕ}
    (hx : All (checkFactor expLarge x) 833) (hy : All (checkFactor expSmall y) 1024)
    (hp : Matrix (checkProduct x y a b) 1024 833) (k : ℕ) (hk : k ≤ 851968) :
    Radar.get table.exp k = (stepExp a b k).val := by
  have hi : k/1024 < 833 := by omega
  have hj : k%1024 < 1024 := by omega
  have h := up_eq (hp (k/1024) hi (k%1024) hj)
  rw [B.val_mul,factor_eq (hx _ hi),factor_eq (hy _ hj),expLarge_eq,expSmall_eq] at h
  have he : k < 2*Slope.maxP + 1 := Nat.lt_succ_of_le hk
  simp only [table,Slope.guide,Slope.exps,show (2*Slope.maxP)/1024+1 = 833 by decide,
    TrackTint.arr_lookup _ he,TrackTint.arr_lookup _ hi,TrackTint.arr_lookup _ hj]
  exact h

namespace Build
open Lean

def makeFactors (f : ℕ → B) (count shift : ℕ) : ℕ × ℕ := Id.run do
  let mut x := 0
  let mut a := 0
  for i in [0:count] do
    let v := f i
    let c := v.c.p-v.c.n
    x := x + ((((c <<< 128) + v.e)) <<< (448*i))
    a := a + ((c >>> shift) <<< (176*i))
  return (x,a)

def saveFactors (f : ℕ → B) (count shift : ℕ) (raw packed : Name) : CoreM Unit := do
  let (x,a) := makeFactors f count shift
  TrackTint.Build.literal raw x
  TrackTint.Build.literal packed a

end Build
end TrackSlope
