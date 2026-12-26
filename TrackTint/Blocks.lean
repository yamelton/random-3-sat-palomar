module
public import Lean
@[expose] public section


/-! Block proofs for a Boolean on a finite range. A separate kernel
conversion closes each block. This bounds the lifetime of reduction caches. -/
namespace TrackTint

def slice (width word i : Nat) :=
  Nat.land (Nat.shiftRight word (Nat.mul width i)) (Nat.sub (Nat.pow 2 width) 1)

def run (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => run f start n && f (Nat.add start n)

def All (f : Nat → Bool) (n : Nat) : Prop := ∀ j < n, f j = true

theorem init (f : Nat → Bool) : All f 0 :=
  fun i h => (Nat.not_lt_zero i h).elim

theorem append (f : Nat → Bool) (start n : Nat)
    (h : All f start) (e : run f start n = true) : All f (start+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp e
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · exact ih hl j hj
    · exact hr

namespace Build
open Lean

def yes (v : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) v (mkConst ``Bool.true)

def reflTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

def defineWord (nm : Name) (value : Expr) : CoreM Unit :=
  addDecl (.defnDecl {
    name:=nm, levelParams:=[], type:=mkConst ``Nat, value:=value,
    hints:=.regular 24, safety:=.safe})

def literal (nm : Name) (n : Nat) : CoreM Unit := defineWord nm (mkRawNatLit n)

def prove (nm : Name) (f : Expr) (size block : Nat) : CoreM Unit := do
  unless block > 0 do throwError "Block length must be positive."
  let mut h := mkApp (mkConst ``TrackTint.init) f
  for k in [0:(size+block-1)/block] do
    let i := k*block
    let ni := mkRawNatLit i
    let n := mkRawNatLit (min block (size-i))
    let v := mkApp3 (mkConst ``TrackTint.run) f ni n
    let b := Name.num nm i
    addDecl (.thmDecl {name:=b, levelParams:=[], type:=yes v, value:=reflTrue})
    h := mkApp5 (mkConst ``TrackTint.append) f ni n h (mkConst b)
  let ty := mkApp2 (mkConst ``TrackTint.All) f (mkRawNatLit size)
  addDecl (.thmDecl {name:=nm, levelParams:=[], type:=ty, value:=h})

end Build
end TrackTint
