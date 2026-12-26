module
public import TrackMidpoint.LowProgram
import all TrackMidpoint.LowProgram
@[expose] public section


/-! Combine the final two shifts and masks in the packed weighting
step. A single mask suffices for each group of eight output lanes. -/
namespace TrackMidpoint.Low.Direct
open TrackPower.Dense TrackBatch
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def mask (n : Nat) := Nat.mul (Nat.sub (Nat.pow 2 82) 1) (Lanes.ones 128 n)

theorem mask_eq (n : Nat) : mask n = Radix.forward 128 n (fun _ => 2^82-1) := by
  change (2^82-1) * Lanes.ones 128 n = _
  rw [Lanes.ones_eq (by decide),Lanes.scale]
  simp only [Nat.mul_one]

def crop (z k : Nat) :=
  Nat.land (Nat.shiftRight z (Nat.add 46 (Nat.mul 1024 k))) (mask 8)

theorem crop_eq {k : Nat} (hk : k < 21) (z : Nat) :
    crop z k = digit 1024 (Lanes.divide 168 z) k := by
  have hm : digit 1024 (mask 168) k = mask 8 := by
    rw [mask_eq,mask_eq]
    exact Lanes.slice (w:=128) (m:=8) (n:=21) (f:=fun _ => 2^82-1)
      (fun _ _ => show (2^82-1:Nat) < 2^128 from by decide) hk
  change z >>> (46+1024*k) &&& mask 8 =
    ((((z >>> 46) &&& mask 168) >>> (1024*k)) &&& (2^1024-1))
  rw [Nat.shiftRight_and_distrib,Nat.and_assoc,← hm]
  have hs : (z >>> 46) >>> (1024*k) = z >>> (46+1024*k) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul,pow_add]
  rw [hs]
  rfl

def source (k : Nat) : Program.Source :=
  let v := Lanes.ones 128 168
  let base := Nat.shiftLeft v 112
  let offset := Nat.add 46 (Nat.mul 1024 k)
  let m := mask 8
  fun x a b c d =>
    let sub := Nat.shiftLeft (Nat.add x.re x.im) 63
    let u := Nat.sub (Nat.add (Nat.add (Nat.mul a x.re) (Nat.mul b x.im)) base)
      (Nat.add sub (Nat.mul (Nat.shiftLeft (Nat.add a b) 47) v))
    let w := Nat.sub (Nat.add (Nat.add (Nat.mul c x.re) (Nat.mul d x.im)) base)
      (Nat.add sub (Nat.mul (Nat.shiftLeft (Nat.add c d) 47) v))
    Nat.add (Nat.mul x.wideRe (Nat.land (Nat.shiftRight u offset) m))
      (Nat.mul x.wideIm (Nat.land (Nat.shiftRight w offset) m))

theorem source_eq {k : Nat} (hk : k < 21) : source k = Program.weigh (Program.piece k) := by
  funext x a b c d
  change x.wideRe * crop (LowWord.prepare 168 a b x.re x.im) k +
      x.wideIm * crop (LowWord.prepare 168 c d x.re x.im) k = _
  rw [crop_eq hk,crop_eq hk]
  rfl

theorem valid (r : Nat) (M : Rows) (T : FormData) (sx i z : Nat) (p : Program.Compact)
    (hc : p = Program.compact r M T (i/105) (i/21%5))
    (h : z = finish r sx (p Nat.add (source (i%21)))) : SliceOK r M T sx i z := by
  rw [source_eq (Nat.mod_lt _ (by decide))] at h
  exact Program.compact_valid r M T sx i z p hc h

/-- A tail program reads the rows starting at h. -/
def suffix (h t : Nat) (M : Rows) (T : FormData) (a b : Nat) : Program.Compact :=
  Program.compact t (fun k => M (h+k)) (fun k => T (h+k)) a b

theorem append (h t : Nat) (M : Rows) (T : FormData) (a b : Nat) (f : Program.Source) :
    Program.compact (h+t) M T a b Nat.add f =
    Program.compact h M T a b Nat.add f + suffix h t M T a b Nat.add f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := f (M (h+t)) (T (h+t) (2*a) (2*b)) (T (h+t) (2*a) (2*b+1))
      (T (h+t) (2*a+1) (2*b)) (T (h+t) (2*a+1) (2*b+1))
    change Program.compact (h+t) M T a b Nat.add f + x =
      Program.compact h M T a b Nat.add f + (suffix h t M T a b Nat.add f + x)
    rw [ih,Nat.add_assoc]

/-- Independently check both programs against the coefficient table. Only
the evaluated tail can be reused, and its equality is required explicitly. -/
theorem split_valid (h t : Nat) (M : Rows) (T : FormData) (sx i z : Nat)
    (p q : Program.Compact) (u : Nat)
    (hp : p = Program.compact h M T (i/105) (i/21%5))
    (hq : q = suffix h t M T (i/105) (i/21%5))
    (hu : u = q Nat.add (source (i%21)))
    (hz : z = finish (h+t) sx (p Nat.add (source (i%21)) + u)) :
    SliceOK (h+t) M T sx i z := by
  apply valid (h+t) M T sx i z _ rfl
  rw [append,← hp,← hq,← hu]
  exact hz

#print axioms valid
#print axioms split_valid
end TrackMidpoint.Low.Direct
