module
public import Bypass21.Positions
import all Bypass21.Positions
public meta import Bypass21.Positions
public import TrackBatch.Coordinates
import all TrackBatch.Coordinates
public meta import TrackBatch.Coordinates
@[expose] public section


/-! Compact description of the 384 ordered positions of the endpoint design.
Both keys and values are checked by the kernel against the actual lists. -/
namespace Bypass21.Coordinates
open ThreeSat ThreeSat.Batch TrackPower
open TrackBatch.Coordinates (key value)
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200

def describe (w : Nat) : List Entry × List Nat :=
  ((List.range 384).map (key w),(List.range 384).map (value w))

def bounded (w : Nat) :=
  (List.range 384).all fun i =>
    Nat.ble (key w i).1 63 && Nat.ble (key w i).2 21

noncomputable def unroll (xs : List Entry) := (xs,xs.map (fun p => Table.U p.1 p.2))
noncomputable def original := unroll Table.support

def proposal : Nat := Id.run do
  let mut word := 0
  for i in (List.range 71).reverse do
    for l in (List.range 25).reverse do
      let u := ((Table.Build.propose i l) >>> 32) &&& (2^36-1)
      if u > 0 then
        word := (word <<< 64) + i + (l <<< 7) + (u <<< 12)
  return word

open Lean TrackBatch.Index.Build

run_cmd Lean.Elab.Command.liftCoreM do
  let w := proposal
  let n := `Bypass21.Coordinates.word
  define n (mkConst ``Nat) (nat w)
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Entry))
    (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
  let a := mkApp (mkConst ``describe) (mkConst n)
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) ty a (mkConst ``original)
  prove `Bypass21.Coordinates.exact_arrays eq (mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty a)

theorem ready : bounded word = true := by decide +kernel

set_option maxHeartbeats 60000

private theorem extract {α : Type} [Inhabited α] (f : Nat → α) {i : Nat} (hi : i < 384) :
    Phase.lookup ((List.range 384).map f).toArray i = f i := by
  rw [Phase.lookup,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem (by rwa [List.length_range]),List.getElem_range]
  rfl

private theorem transport {w : Nat} {xs : List Entry} (h : describe w = unroll xs) :
    xs.toArray.size = 384 ∧ (∀ i < 384, Phase.lookup xs.toArray i = key w i) ∧
      ∀ i < 384, Phase.lookup (xs.toArray.map fun p => (Table.U p.1 p.2 : Int)) i = (value w i:Int) := by
  simp only [describe,unroll,Prod.mk.injEq] at h
  refine ⟨by rw [← h.1,List.size_toArray,List.length_map,List.length_range],?_,?_⟩
  · intro i hi
    rw [← h.1]
    exact extract _ hi
  · intro i hi
    have he := congrArg (List.map Int.ofNat) h.2
    simp only [List.map_map,Function.comp_def] at he
    rw [List.map_toArray]
    change Phase.lookup (xs.map fun p => Int.ofNat (Table.U p.1 p.2)).toArray i = _
    rw [← he]
    exact extract _ hi

theorem size : Bypass21.positions.size = 384 := (transport (xs:=Table.support) exact_arrays).1

theorem atKey {i : Nat} (hi : i < 384) :
    Phase.lookup Bypass21.positions i = key word i :=
  (transport (xs:=Table.support) exact_arrays).2.1 i hi

theorem atValue {i : Nat} (hi : i < 384) :
    Phase.lookup Bypass21.sizes i = (value word i:Int) :=
  (transport (xs:=Table.support) exact_arrays).2.2 i hi

theorem bounds {i : Nat} (hi : i < 384) :
    (key word i).1 < orders true ∧ (key word i).2 < orders false := by
  have h := List.all_eq_true.mp ready i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨Nat.lt_succ_of_le h.1,Nat.lt_succ_of_le h.2⟩

#print axioms Bypass21.Coordinates.atKey
#print axioms Bypass21.Coordinates.atValue
#print axioms Bypass21.Coordinates.bounds
end Bypass21.Coordinates
