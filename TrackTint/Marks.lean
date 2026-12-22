module
public import TrackTint.Panel
import all TrackTint.Panel
public import TrackTint.Powers
import all TrackTint.Powers
@[expose] public section


/-!
Pack the upper triangular list and check the log2 index explicitly.
The index only affects the integer logarithm calculation and is verified
by the two bounding powers of two.
-/
namespace TrackTint
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open ThreeSat ThreeSat.Enclosure TrackPower TrackStability

structure Input where
  x : ℕ
  weight : ℕ
  count : ℕ
  index : ℕ

namespace Input

def read (z i : ℕ) : Input :=
  let v := Nat.shiftRight z (300*i)
  ⟨slice 130 v 0,slice 150 (v >>> 130) 0,slice 2 (v >>> 280) 0,slice 8 (v >>> 282) 0⟩

def shift (a : Input) := 130-(a.index+1)

def ok (a : Input) (i : ℕ) : Bool :=
  Nat.ble (2^a.index) a.x && Nat.ble (a.x+1) (2^(a.index+1)) &&
  Nat.ble (a.x*2^a.shift) (2^130) && Nat.ble a.count 2 &&
  decide (sample i = (a.count, ((a.x:ℤ),(a.weight:ℤ))))

structure Exact (a : Input) (i : ℕ) : Prop where
  mark : sample i = (a.count,((a.x:ℤ),(a.weight:ℤ)))
  log : a.x.log2 = a.index
  size : a.x*2^a.shift ≤ 2^130
  count : a.count ≤ 2

theorem ok_sound {a : Input} {i : ℕ} (h : a.ok i = true) : Exact a i := by
  simp only [ok,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hu⟩,hs⟩,hc⟩,he⟩ := h
  have hp := lt_of_lt_of_le (Nat.pow_pos (by decide +kernel)) hl
  exact ⟨he,(Nat.log2_eq_iff hp.ne').mpr ⟨hl,hu⟩,hs,hc⟩

def prec := 10^34
def series (p q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2*prec*p/q,0)
  | j+1 =>
    let s := series p q j
    (s.1*(p*p)/(q*q),s.2+s.1/(2*j+1))

def halfLog (x d : ℕ) := (series (d-x) (d+x) 34).2
def fixed (a : Input) :=
  a.shift*halfLog 1 2 + halfLog (a.x*2^a.shift) (2^130)

theorem val_series (p q j : ℕ) :
    (((series p q j).1:ℤ),((series p q j).2:ℤ)) = FixedLog.series p q j := by
  induction j with
  | zero =>
    simp only [series,FixedLog.series,Int.natCast_ediv,Int.natCast_mul,
      Int.natCast_zero,Nat.cast_ofNat,prec,FixedLog.prec,Int.natCast_pow]
  | succ j ih =>
    rw [series,FixedLog.series,← ih]
    simp only [Int.natCast_ediv,Int.natCast_mul,Int.natCast_add,Nat.cast_ofNat,Int.natCast_one]

theorem val_halfLog (x d : ℕ) (h : x ≤ d) :
    (halfLog x d:ℤ) = FixedLog.halfLog x d := by
  have he := congrArg Prod.snd (val_series (d-x) (d+x) 34)
  rw [Int.natCast_sub h,Int.natCast_add] at he
  exact he

theorem val_fixed {a : Input} {i : ℕ} (h : a.Exact i) :
    (a.fixed:ℤ) = FixedLog.fixed 130 a.x := by
  have hk : FixedLog.shift 130 a.x = a.shift := by
    simp [FixedLog.shift,shift,h.log]
  rw [fixed,FixedLog.fixed,hk,Int.natCast_add,Int.natCast_mul,val_halfLog 1 2 (by decide +kernel),
    val_halfLog _ _ h.size]
  simp only [FixedLog.ln2,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]

def logs (a : Input) := (((B.nat a.fixed).grow (400000*d)).div prec).neg

theorem val_logs {a : Input} {i : ℕ} (h : a.Exact i) :
    a.logs.val = Phase.logs (sample i).2 := by
  simp only [logs,B.val_neg,B.val_div,B.val_grow,B.val_nat,val_fixed h,
    Int.natCast_mul,Nat.cast_ofNat,cast_d,prec,Int.natCast_pow,Phase.logs,h.mark,FixedLog.prec]

def real (a : Input) := (a.logs.div 2).evalExp
def imag (N : ℕ) (a : Input) := (C.mk B.zero (a.logs.div (2*N))).evalExp

theorem val_real {a : Input} {i : ℕ} (h : a.Exact i) : a.real.val = Phase.half (sample i).2 := by
  simp only [real,B.val_evalExp,B.val_div,val_logs h,Nat.cast_ofNat,Phase.half]

theorem val_imag (N : ℕ) {a : Input} {i : ℕ} (h : a.Exact i) :
    (a.imag N).val = Phase.turn N (sample i).2 := by
  rw [imag,C.val_evalExp]
  simp only [C.val,B.val_zero,B.val_div,Int.natCast_mul,Nat.cast_ofNat,
    val_logs h,Phase.turn]

end Input

def validMark (word i : ℕ) := (Input.read word i).ok i

namespace Build

def packMarks : Nat := Id.run do
  let mut z := 0
  for (m,x,w) in (upper Reference.atoms).reverse do
    let a := x.toNat
    let b := w.toNat
    let y := a + (b <<< 130) + (m <<< 280) + (a.log2 <<< 282)
    z := (z <<< 300) + y
  return z

open Lean
def marks (name proof : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  literal name packMarks
  let f := mkApp (mkConst ``TrackTint.validMark) (mkConst name)
  prove proof f M 32
  IO.println s!"Checked {M} product marks in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats."

end Build
end TrackTint
