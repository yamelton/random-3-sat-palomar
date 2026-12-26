module
public import TrackPower.PowerPlan
import all TrackPower.PowerPlan
public meta import TrackPower.PowerPlan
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

run_cmd Lean.Elab.Command.liftCoreM do
  for a in [true,false] do
    PowerPlan.Build.install a
    for neg in [true,false] do
      PowerPlan.Build.buildRule (nameFn a neg) a neg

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

/-- Close the value proof using the three ranges from the joint checks.
The explicit endpoints are checked against the lengths in `sufficient`. -/
theorem finishLeft
    (lo : Checked (run Left.negative false) 0 31)
    (mid : Checked (run Left.positive false) 31 273)
    (hi : Checked (run Left.positive true) 0 6784) : targetLeft :=
  sufficient true left (by decide +kernel) Left.negative Left.positive
    Left.negative.correct Left.positive.correct lo mid hi

theorem finishRight
    (lo : Checked (run Right.negative false) 0 31)
    (mid : Checked (run Right.positive false) 31 273)
    (hi : Checked (run Right.positive true) 0 3184) : targetRight :=
  sufficient false right (by decide +kernel) Right.negative Right.positive
    Right.negative.correct Right.positive.correct lo mid hi

end Make
end TrackPower
