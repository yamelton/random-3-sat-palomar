module
public import TrackPower.Make
import all TrackPower.Make
@[expose] public section


/-! Blocked conversion of samples. Each block is a theorem whose
kernel proof is reflexivity. The join tracks the exact index range. -/
namespace TrackPower
open Lean ThreeSat.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def sampleBlock (p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => sampleBlock p a n && p (a+n)

theorem sample_checked (p : ℕ → Bool) (a n : ℕ) (h : sampleBlock p a n = true) :
    Checked p a n := by
  induction n with
  | zero => intro i hi hu;omega
  | succ n ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    intro i hi hu
    by_cases hz : i = a+n
    · exact hz.symm ▸ hr
    · exact ih hl i hi (by omega)

theorem combine (p : ℕ → Bool) (a n k : ℕ) (h : Checked p a n)
    (w : sampleBlock p (a+n) k = true) : Checked p a (n+k) := by
  intro i hi hu
  by_cases hz : i < a+n
  · exact h i hi hz
  · exact sample_checked p (a+n) k w i (by omega) (by omega)

theorem nil (p : ℕ → Bool) (a : ℕ) : Checked p a 0 :=
  fun i hi hu => (Nat.not_lt_of_ge hi (by simpa using hu)).elim

namespace Make
def tag (a : Bool) := if a then `TrackPower.Left else `TrackPower.Right
def nameFn (a neg : Bool) := tag a ++ (if neg then `negative else `positive)
def side (a : Bool) := mkConst (if a then ``left else ``right)
def build (a neg : Bool) : CoreM Unit := do
  let nm := nameFn a neg
  -- The initial 31 samples have a negative argument. The short range
  -- is cheap enough for direct conversion, including rounded-up magnitudes.
  if neg then
    let ty := mkConst ``Rule
    let code := original a neg
    addDecl (.defnDecl {name:=nm,levelParams:=[],type:=ty,value:=code,hints:=.regular 24,safety:=.safe})
    addDecl (.thmDecl {
      name:=nm ++ `correct,levelParams:=[],
      type:=mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst nm) code,
      value:=mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty (mkConst nm)})
    return
  let group := nm ++ `sum
  let l := listExpr a
  let ty := mkConst ``Rule
  let ta := bool a
  let tn := bool neg
  let h := mkApp3 (mkConst ``aggregate) ta tn l
  register group (groupCode a neg (data a).toList) h (mkConst ``TrackPower.Total)
  let code := mkApp3 (mkConst ``TrackPower.join) ta tn (mkConst group)
  addDecl (.defnDecl {name:=nm,levelParams:=[],type:=ty,value:=code,hints:=.regular 24,safety:=.safe})
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst nm) (original a neg)
  let pr := mkApp7 (mkConst ``joined) ta tn l (mkConst group) (mkConst nm)
    (mkConst (group ++ `correct)) (mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty (mkConst nm))
  addDecl (.thmDecl {name:=nm ++ `correct,levelParams:=[],type:=eq,value:=pr})

def proveRange (nm : Name) (p : Expr) (a n step : Nat) : CoreM Unit := do
  let z := mkRawNatLit a
  let mut h := mkApp2 (mkConst ``nil) p z
  let mut j := 0
  let t ← IO.monoMsNow
  if step == 0 then throwError "Empty block"
  for i in [0:(n+step-1)/step] do
    let m := min (n-j) step
    let block := mkApp3 (mkConst ``sampleBlock) p (mkRawNatLit (a+j)) (mkRawNatLit m)
    let w := Name.num nm (a+j)
    addDecl (.thmDecl {name:=w,levelParams:=[],type:=yes block,value:=byRefl})
    h := mkApp6 (mkConst ``combine) p z (mkRawNatLit j) (mkRawNatLit m) h (mkConst w)
    j := j+m
    if i % 16 == 0 || j == n then
      IO.println s!"{nm}: {j}/{n} samples in {(← IO.monoMsNow)-t} ms."
      (← IO.getStdout).flush
  addDecl (.thmDecl {name:=nm,levelParams:=[],type:=mkApp3 (mkConst ``Checked) p z (mkRawNatLit n),value:=h})

def predicate (a neg b : Bool) :=
  mkApp2 (mkConst ``TrackPower.run) (mkConst (nameFn a neg)) (bool b)

def targetLeft := decide (pass true left = true) = true
def targetRight := decide (pass false right = true) = true

def certify (a : Bool) (step : Nat) : CoreM Unit := do
  let s := tag a
  let cert := s ++ `ok
  let pass := s ++ `valid
  addDecl (.thmDecl {name:=pass,levelParams:=[],type:=yes (mkApp (mkConst ``valid) (listExpr a)),value:=byRefl})
  proveRange (s ++ `lo) (predicate a true false) 0 31 1
  proveRange (s ++ `mid) (predicate a false false) 31 273 step
  proveRange (s ++ `hi) (predicate a false true) 0 (limit a*120+64) step
  let hn := nameFn a true
  let hp := nameFn a false
  let h := mkAppN (mkConst ``sufficient) #[bool a,side a,mkConst pass,mkConst hn,
    mkConst hp,mkConst (hn ++ `correct),mkConst (hp ++ `correct),
    mkConst (s ++ `lo),mkConst (s ++ `mid),mkConst (s ++ `hi)]
  let target := if a then ``targetLeft else ``targetRight
  addDecl (.thmDecl {name:=cert,levelParams:=[],type:=mkConst target,value:=h})

end Make
end TrackPower
