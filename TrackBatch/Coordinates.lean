module
public import ThreeSat.Batch.Verify
import all ThreeSat.Batch.Verify
public meta import ThreeSat.Batch.Verify
public import TrackBatch.Index
import all TrackBatch.Index
public meta import TrackBatch.Index
public import TrackPower.Dense
import all TrackPower.Dense
public meta import TrackPower.Dense
@[expose] public section


/-! Compact description of exactly the 336 ordered positions and
their scale factors. The kernel checks both lists against their source values. -/
namespace TrackBatch.Coordinates
open ThreeSat ThreeSat.Batch TrackPower
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200

def key (w i : Nat) : Entry :=
  let v := Dense.digit 64 w i
  (Nat.land v 127, Nat.land (Nat.shiftRight v 7) 31)

def value (w i : Nat) := Nat.shiftRight (Dense.digit 64 w i) 12

def describe (w : Nat) : List Entry × List Nat :=
  ((List.range 336).map (key w),(List.range 336).map (value w))

def unroll (xs : List Entry) := (xs,xs.map (fun p => Curvature.U p.1 p.2))

def original := unroll Curvature.support

def bounded (w : Nat) :=
  (List.range 336).all fun i =>
    Nat.ble (key w i).1 63 && Nat.ble (key w i).2 21

def proposal : Nat := Id.run do
  let mut word := 0
  for p in Curvature.support.reverse do
    let x := p.1 + (p.2 <<< 7) + (Curvature.U p.1 p.2 <<< 12)
    word := (word <<< 64)+x
  return word

open Lean Index.Build

run_cmd Lean.Elab.Command.liftCoreM do
  let w := proposal
  let n := `TrackBatch.Coordinates.word
  define n (mkConst ``Nat) (nat w)
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Entry))
    (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
  let a := mkApp (mkConst ``describe) (mkConst n)
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) ty a (mkConst ``original)
  prove `TrackBatch.Coordinates.exact_arrays eq (mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty a)

theorem ready : bounded word = true := by decide +kernel

set_option maxHeartbeats 60000

private theorem extract {α : Type} [Inhabited α] (f : Nat → α) {i : Nat} (hi : i < 336) :
    Phase.lookup ((List.range 336).map f).toArray i = f i := by
  rw [Phase.lookup,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem (by rwa [List.length_range]),List.getElem_range]
  rfl

private theorem transport {w : Nat} {xs : List Entry} (h : describe w = unroll xs) :
    xs.toArray.size = 336 ∧ (∀ i < 336, Phase.lookup xs.toArray i = key w i) ∧
      ∀ i < 336, Phase.lookup (xs.toArray.map fun p => (Curvature.U p.1 p.2 : Int)) i = (value w i:Int) := by
  simp only [describe,unroll,Prod.mk.injEq] at h
  refine ⟨by rw [← h.1,List.size_toArray,List.length_map,List.length_range],?_,?_⟩
  · intro i hi
    rw [← h.1]
    exact extract _ hi
  · intro i hi
    have he := congrArg (List.map Int.ofNat) h.2
    simp only [List.map_map,Function.comp_def] at he
    rw [List.map_toArray]
    change Phase.lookup (xs.map fun p => Int.ofNat (Curvature.U p.1 p.2)).toArray i = _
    rw [← he]
    exact extract _ hi

theorem size : positions.size = 336 := (transport (xs:=Curvature.support) exact_arrays).1

theorem atKey {i : Nat} (hi : i < 336) :
    Phase.lookup positions i = key word i :=
  (transport (xs:=Curvature.support) exact_arrays).2.1 i hi

theorem atValue {i : Nat} (hi : i < 336) :
    Phase.lookup sizes i = (value word i:Int) :=
  (transport (xs:=Curvature.support) exact_arrays).2.2 i hi

theorem bounds {i : Nat} (hi : i < 336) :
    (key word i).1 < orders true ∧ (key word i).2 < orders false := by
  have h := List.all_eq_true.mp ready i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨Nat.lt_succ_of_le h.1,Nat.lt_succ_of_le h.2⟩

#print axioms TrackBatch.Coordinates.atKey
#print axioms TrackBatch.Coordinates.atValue
#print axioms TrackBatch.Coordinates.bounds
end TrackBatch.Coordinates
