module
public import BypassFinite.Shared
import all BypassFinite.Shared
@[expose] public section


/-! Exact integer comparisons for 512 elementary intervals. Every quotient
has a positive denominator. The test only uses natural arithmetic. -/
namespace BypassFinite.SharedGrid
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

structure Fraction where
  n : ℕ
  d : ℕ

namespace Fraction

def add (x y : Fraction) :=
  Fraction.mk (x.n*y.d+y.n*x.d) (x.d*y.d)
def scale (x : Fraction) (c : ℕ) := Fraction.mk (c*x.n) x.d
def le (x y : Fraction) := Nat.ble (x.n*y.d) (y.n*x.d)
def Good (x : Fraction) := 0<x.d
noncomputable def val (x : Fraction) := (x.n:ℝ)/x.d

theorem Good.add {x y : Fraction} (h : x.Good) (g : y.Good) : (x.add y).Good :=
  Nat.mul_pos h g

theorem Good.scale {x : Fraction} (h : x.Good) (c : ℕ) : (x.scale c).Good := h

theorem add_val {x y : Fraction} (h : x.Good) (g : y.Good) :
    (x.add y).val=x.val+y.val := by
  have p : 0<(x.d:ℝ) := by exact_mod_cast (show 0<x.d from h)
  have q : 0<(y.d:ℝ) := by exact_mod_cast (show 0<y.d from g)
  simp only [add,val,Nat.cast_mul,Nat.cast_add]
  field_simp

theorem scale_val (x : Fraction) (c : ℕ) : (x.scale c).val=(c:ℝ)*x.val := by
  rw [scale,val,val,Nat.cast_mul,mul_div_assoc]

theorem le_val {x y : Fraction} (h : x.Good) (g : y.Good) (e : x.le y=true) :
    x.val≤y.val := by
  have p : 0<(x.d:ℝ) := by exact_mod_cast (show 0<x.d from h)
  have q : 0<(y.d:ℝ) := by exact_mod_cast (show 0<y.d from g)
  rw [val,val,div_le_div_iff₀ p q]
  exact_mod_cast Nat.ble_eq.mp e

end Fraction

def den (s i : ℕ) := 10240+s*(512-i)
def numerator (s i : ℕ) := 10240-s*i

def estimate (s i j : ℕ) : Fraction :=
  ⟨(20*(i+1))*(numerator s i)^j,den s (i+1)*(den s i)^j⟩

def envelope (i j : ℕ) : Fraction :=
  ((estimate 17 i j).scale 528).add ((estimate 10 i j).scale 462) |>.add
    ((estimate 0 i j).scale 10)

def limit (i j : ℕ) : Fraction :=
  ⟨(sharedPair j).1*512^2+(sharedPair j).2*i^2,512^2⟩

theorem den_pos (s i : ℕ) : 0<den s i := by unfold den; omega
theorem estimate_good (s i j : ℕ) : (estimate s i j).Good :=
  Nat.mul_pos (den_pos _ _) (pow_pos (den_pos _ _) _)

theorem comparison {i j : ℕ} (h : (envelope i j).le (limit i j)=true) :
    (envelope i j).val≤(limit i j).val :=
  Fraction.le_val ((((estimate_good 17 i j).scale 528).add ((estimate_good 10 i j).scale 462)).add
    ((estimate_good 0 i j).scale 10)) (by decide : 0<512^2) h

def scan (p : ℕ → Bool) (n : ℕ) :=
  Nat.rec (motive:=fun _ => Bool) true (fun i a => a && p i) n

theorem scan_apply {p : ℕ → Bool} {n : ℕ} (h : scan p n=true) {i : ℕ} (hi : i<n) :
    p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (scan p n && p n)=true at h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl
    · exact ih u a
    · exact v

def check := scan (fun j => scan (fun i => (envelope i j).le (limit i j)) 512) 5

set_option maxHeartbeats 0 in
theorem verified : check=true := by decide +kernel

theorem cell_bound {i j : ℕ} (hi : i<512) (hj : j<5) :
    (envelope i j).val≤(limit i j).val :=
  comparison (scan_apply (scan_apply verified hj) hi)

#print axioms cell_bound

end BypassFinite.SharedGrid
