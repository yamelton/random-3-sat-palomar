module
public import BypassFinite.Control
import all BypassFinite.Control
@[expose] public section


/-! The two nonnegative dyadic coefficient tables and the six
Taylor coefficients of the inverse square root. -/
noncomputable section
namespace BypassFinite

def qNum : ℕ → ℕ
  | 0 => 256
  | 1 => 128
  | 2 => 96
  | 3 => 80
  | 4 => 70
  | 5 => 63
  | _ => 0

def pNum0 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 233
  | 3 => 7512
  | 4 => 12915
  | 5 => 12933
  | 6 => 9749
  | 7 => 8163
  | 8 => 6593
  | 9 => 5153
  | 10 => 3824
  | 11 => 2938
  | 12 => 2171
  | 13 => 1584
  | 14 => 1198
  | 15 => 855
  | 16 => 600
  | 17 => 421
  | 18 => 350
  | 19 => 379
  | _ => 0

def pNum1 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 932
  | 5 => 5505
  | 6 => 8715
  | 7 => 7519
  | 8 => 5530
  | 9 => 4360
  | 10 => 3490
  | 11 => 2730
  | 12 => 1997
  | 13 => 1500
  | 14 => 1144
  | 15 => 811
  | 16 => 473
  | 17 => 255
  | 18 => 138
  | 19 => 1007
  | _ => 0

def qc (j : ℕ) : ℝ := (qNum j : ℝ)/256

def proposal (y : ℕ) (ps : ℕ → ℕ) : Plan where
  N := 20
  J := 6
  Y := (y:ℝ)/100000
  p k := (ps k:ℝ)/10^6
  q := qc

def plan0 := proposal 121 pNum0
def plan1 := proposal 837 pNum1
def fee0 : ℝ := 113/10000
def fee1 : ℝ := 12182/10^6

end BypassFinite
