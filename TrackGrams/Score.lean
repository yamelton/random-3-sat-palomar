module
public import TrackGrams.BoundPack
import all TrackGrams.BoundPack
public import TrackGrams.ModeOutput
import all TrackGrams.ModeOutput
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.ThreeBox

def SignedBox.scale (x : SignedBox) (m : ℕ) : SignedBox :=
  ⟨x.negative,downMul m x.lo,upMul m x.hi⟩

def SignedBox.prod (x y : SignedBox) : SignedBox :=
  ⟨xor x.negative y.negative,downMul x.lo y.lo,upMul x.hi y.hi⟩

structure Score where
  ll : ℕ
  lr : ℕ
  hl : ℕ
  hr : ℕ

def Score.value (s : Score) : I :=
  ⟨(s.ll:ℤ)-s.lr,(s.hl:ℤ)-s.hr⟩

def Score.ofI (x : I) : Score :=
  ⟨x.lo.toNat,(-x.lo).toNat,x.hi.toNat,(-x.hi).toNat⟩

def Score.add (s : Score) (x : SignedBox) : Score :=
  cond x.negative
    ⟨s.ll,Nat.add s.lr x.hi,s.hl,Nat.add s.hr x.lo⟩
    ⟨Nat.add s.ll x.lo,s.lr,Nat.add s.hl x.hi,s.hr⟩

def Score.cell (p : ℕ) (a b : Averages) (i : ℕ) (s : Score) :=
  s.add (((a.get i).scale (digit p i)).prod (b.get i))

def Score.block (p : ℕ) (a b : Averages) (s : Score) (k : ℕ) :=
  Nat.rec (motive:=fun _ => Score) s (Score.cell p a b) k

def Work.batch (w : Work) (n r q : ℕ) :=
  w.book.averages (Nat.add (Nat.mul 12 (Nat.add (Nat.mul 17 n) r)) q)

def Score.next (e : Trial) (n r c q : ℕ) (s : Score) :=
  Score.block (e.packs n q) (e.w.batch n r q) (e.w.batch n c q) s 64

def Score.sweep (e : Trial) (n r c : ℕ) (s : Score) (m : ℕ) :=
  Nat.rec (motive:=fun _ => Score) s (Score.next e n r c) m

structure MatrixStep where
  good : Bool
  score : Score

def Trial.diagonal (e : Trial) (r c : ℕ) : I :=
  if r=c then
    sub (divPos (sub e.frame.sigma e.frame.tau) (SPA.scale (point (digit e.frame.active r)) (r+1)))
      (overNat e.base (r+1))
  else zero

def Trial.correction (e : Trial) (r c n : ℕ) :=
  mul (sub (e.sn n) e.base)
    ((e.w.book.gram (Nat.add (Nat.mul 8 e.w.code) n)).get (triangle r c))

def matrixFirst (e : Trial) (r c : ℕ) : MatrixStep :=
  let v := e.diagonal r c
  ⟨ok v,Score.ofI v⟩

def matrixNext (e : Trial) (r c n : ℕ) (s : MatrixStep) : MatrixStep :=
  let v := sub s.score.value (e.correction r c n)
  ⟨s.good && ok v,Score.sweep e n r c (Score.ofI v) e.w.T⟩

def matrixAt (e : Trial) (r c m : ℕ) :=
  Nat.rec (motive:=fun _ => MatrixStep) (matrixFirst e r c) (matrixNext e r c) m

structure RawEntry where
  low : ℕ
  high : ℕ

def RawEntry.value (v : RawEntry) := biasedPair v.low v.high

def RawEntry.test (v : RawEntry) (e : Trial) (r c : ℕ) :=
  let t := matrixAt e r c 8
  let y := t.score.value
  t.good && decide (y.lo=v.value.lo ∧ y.hi=v.value.hi)

def rowNumber (t n : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun k u =>
    cond (Nat.ble (triangle (k+1) 0) t) (Nat.add k 1) u) n

def matrixTest (trial : ℕ → Trial) (i : ℕ) (v : RawEntry) :=
  let e := trial (Nat.div i 153)
  let t := Nat.mod i 153
  let r := rowNumber t 16
  cond (Nat.ble e.frame.dim r) true (v.test e r (Nat.sub t (triangle r 0)))

def matrixEntries (u : ℕ → RawEntry) (p d : ℕ) :=
  row (fun j => (u (Nat.add (Nat.mul p 153) j)).value) (triangle d 0)

end TrackGrams
