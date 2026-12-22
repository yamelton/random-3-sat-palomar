module
public import TrackTint.Marks
import all TrackTint.Marks
@[expose] public section


/-! Stream the packed product marks from left to right so each original
list cell is only decoded once. -/
namespace TrackTint
open ThreeSat

def matchesInput (a : Input) (p : Weighted) :=
  Nat.ble (2^a.index) a.x && Nat.ble (a.x+1) (2^(a.index+1)) &&
  Nat.ble (a.x*2^a.shift) (2^130) && Nat.ble a.count 2 &&
  decide (p = (a.count,((a.x:ℤ),(a.weight:ℤ))))

def listOK (z : ℕ) : ℕ → List Weighted → Bool
  | _,[] => true
  | i,p::ps => matchesInput (Input.read z i) p && listOK z (i+1) ps

theorem listOK_get {z : ℕ} (a : ℕ) (ps : List Weighted) (h : listOK z a ps = true)
    (i : ℕ) (hi : i < ps.length) :
    matchesInput (Input.read z (a+i)) ((ps[i]?).getD default) = true := by
  induction ps generalizing a i with
  | nil => simp at hi
  | cons p ps ih =>
    rw [listOK,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getElem?_cons_succ,show a+i.succ = (a+1)+i by omega]
      exact ih (a+1) h.2 i (Nat.lt_of_succ_lt_succ hi)

def marksOK (z : ℕ) := listOK z 0 (upper Reference.atoms)

theorem checkMarks (z : ℕ) (h : marksOK z = true) : All (validMark z) M := by
  intro i hi
  have he := listOK_get 0 (upper Reference.atoms) h i (by rwa [size_upper])
  rw [zero_add] at he
  exact he

namespace Build
open Lean

def streamMarks (name proof : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  literal name packMarks
  let z := mkConst name
  let v := mkApp (mkConst ``TrackTint.marksOK) z
  let goal := mkApp2 (mkConst ``TrackTint.All) (mkApp (mkConst ``TrackTint.validMark) z)
    (mkRawNatLit M)
  let eq := proof ++ `stream
  addDecl (.thmDecl {name:=eq,levelParams:=[],type:=yes v,value:=reflTrue})
  let pr := mkApp2 (mkConst ``TrackTint.checkMarks) z (mkConst eq)
  addDecl (.thmDecl {name:=proof,levelParams:=[],type:=goal,value:=pr})
  IO.println s!"Checked {M} product marks in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats."

end Build
end TrackTint
