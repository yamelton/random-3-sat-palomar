module
public import TrackMidpoint.LowTrim
import all TrackMidpoint.LowTrim
@[expose] public section


/-! Compare proposed 64-bit rows directly, one digit at a time. A
matching digit supplies the width bound for free. -/
namespace TrackMidpoint.Low.Match
open TrackPower.Dense
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Step := Nat → Nat → Bool → Bool
abbrev Line := Step → Program.Action → Bool

def line (U : Nat → Factor) (W : Nat → Nat) (t n : Nat) : Line :=
  fun add f =>
    Nat.rec (motive := fun _ => Bool) true (fun j acc =>
      add j (f j (U j).d (U j).m (W ((t*5+j%5)*21+j/5/8)) (j/5%8)) acc) n

def step (z : Nat) : Step :=
  fun i q a => a && Nat.beq (digit 64 z i) q && Nat.ble 1 q

def scan (z : Nat) (f : Nat → Nat) (n : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => step z i (f i) a) n

theorem combine (z a b : Nat) : z%a + (z/a%b)*a = z%(a*b) := by
  have he := Nat.mod_add_div (z%(a*b)) a
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self,Nat.mul_comm a (z/a%b)] at he
  exact he

theorem scan_sound (z : Nat) (f : Nat → Nat) (n : Nat) (h : scan z f n = true) :
    stream f n = (z%(2^64)^n,true) := by
  induction n with
  | zero => simp [stream,Nat.mod_one]
  | succ n ih =>
    change (scan z f n && Nat.beq (digit 64 z n) (f n) && Nat.ble 1 (f n)) = true at h
    simp only [Bool.and_eq_true,Nat.beq_eq] at h
    have hu : fits 64 (f n) = true := by
      rw [fits_iff,← h.1.2,digit_eq]
      exact Nat.mod_lt _ (by decide)
    change ((stream f n).1 + (f n <<< (64*n)),(stream f n).2 && fits 64 (f n) &&
      Nat.ble 1 (f n)) = _
    rw [ih h.1.1,hu,h.2,←h.1.2,digit_eq,Nat.shiftLeft_eq,pow_mul,pow_succ (2^64:Nat) n]
    exact congrArg (fun w => (w,true)) (combine z ((2^64)^n) (2^64))

def execute (gap theta : Nat) (U : Nat → Factor) (i z : Nat) (p : Line) :=
  Nat.beq (Nat.shiftRight z 53120) 0 && p (step z) (Trim.trimmed gap theta (U i) i)

private theorem upper (z n : Nat) (h : z >>> (64*n) = 0) : z < (2^64)^n := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul] at h
  have ht := (Nat.div_lt_iff_lt_mul (by positivity)).mp (show z/((2^64)^n) < 1 from Nat.lt_succ_of_le h.le)
  simpa only [Nat.one_mul] using ht

theorem line_valid (gap theta : Nat) (U : Nat → Factor) (W : Nat → Nat)
    (i z : Nat) (p : Line)
    (hc : p = line U W (i%5) 830) (h : execute gap theta U i z p = true) :
    RowOK gap theta U (get W) i z := by
  rw [execute,hc,Trim.trimmed_eq,Bool.and_eq_true,Nat.beq_eq] at h
  have he := scan_sound z (code gap theta U (get W) i) 830 h.2
  have hz := upper z 830 h.1
  rw [Nat.mod_eq_of_lt hz,stream_eq] at he
  exact he

#print axioms line_valid
end TrackMidpoint.Low.Match
