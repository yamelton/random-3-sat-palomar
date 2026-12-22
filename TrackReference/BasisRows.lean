module
public import TrackReference.StatesMeta
import all TrackReference.StatesMeta
@[expose] public section


/-!
The transfer rows are checked independently. This bounds kernel
memory for the three aggregate computations, including the suffix
charges. Transposition is proved by peeling the outer suffix from
each row and recursively transposing the shortened rows.
-/

namespace TrackReference.BasisRows
open ThreeSat ThreeSat.Reference Packed
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def costs (h : ℕ) (v : V) := (sweep h [v]).1.reverse

def weave : ℕ → M → V :=
  Nat.rec (fun _ => []) fun _ ih R =>
    ih (R.map List.tail) ++ R.map (fun v => v.headD 0)

theorem costs_cons (h : ℕ) (v : V) (hv : v.length = (h+1)*W) :
    costs (h+1) v = costOf (v.drop W) :: costs h (v.drop W) := by
  have ha : lengths (h+1) [v] := by
    intro w hw
    rwa [List.mem_singleton.mp hw]
  rw [costs,sweep_cons _ _ ha,List.reverse_append]
  rfl

theorem weave_eq (h : ℕ) (R : M) (ha : lengths h R) :
    weave h (R.map (costs h)) = (sweep h R).1 := by
  induction h generalizing R with
  | zero => rfl
  | succ h ih =>
    have hd : (R.map (costs (h+1))).map List.tail = (rest R).map (costs h) := by
      simp only [rest,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro v hv
      rw [costs_cons h v (ha v hv)]
      rfl
    have hc : (R.map (costs (h+1))).map (fun v => v.headD 0) = (rest R).map costOf := by
      simp only [rest,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro v hv
      rw [costs_cons h v (ha v hv)]
      rfl
    rw [sweep_cons _ _ ha,← ih _ (lengths_rest ha),← hd,← hc]
    rfl

theorem certifyShape (R : M) (hl : R.length = W) (h : R.all (good C) = true) :
    shape R = true := Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl,h⟩

theorem pushShape (v : V) (R : M) (hv : good C v = true) (hR : R.all (good C) = true) :
    (v::R).all (good C) = true := Bool.and_eq_true_iff.mpr ⟨hv,hR⟩

theorem pushPack (v : V) (R : M) (p : ℤ) (ps : V)
    (hp : p = pack B W H v) (h : ps = rowPacks R) :
    p::ps = rowPacks (v::R) := congrArg₂ List.cons hp h

theorem pushCosts (v : V) (R : M) (d : V) (D : M)
    (hd : d = costs H v) (h : D = R.map (costs H)) :
    d::D = (v::R).map (costs H) := congrArg₂ List.cons hd h

theorem makeReady (R : M) (rows d : V) (D : M) (hs : shape R = true)
    (hr : rows = rowPacks R) (hd : D = R.map (costs H))
    (hw : d = weave H D) : Ready R rows d := by
  refine ⟨hs,hr,?_⟩
  rw [hw,hd,weave_eq _ _ (lengthsOf hs)]
  rfl

open Lean

def setup (name : Name) : CoreM Unit := do
  let R := mkConst `TrackReference.Input.table
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let src := (← StatesMeta.printed).toArray
  let bit := mkConst `Bool
  let vec := StatesMeta.vectorType
  let mat := Packet.lst vec
  let mut tail := Packet.nilE vec
  let mut ps := Packet.nilE Packet.ints
  let mut D := Packet.nilE vec
  let mut hw := Packet.refl bit (mkConst `Bool.true)
  let mut hp := Packet.refl vec ps
  let mut hd := Packet.refl mat D
  for j in [0:src.size] do
    let i := src.size-1-j
    let data := src[i]!
    let v := mkConst (Name.str `TrackReference.Input s!"row{i}")
    let key := Name.num name i
    let good := mkApp2 (mkConst `TrackReference.Packed.good) (mkConst `TrackReference.Packed.C) v
    let hv ← StatesMeta.truth (key ++ `valid) good
    let p := Packet.sint (StatesMeta.poly data)
    let r := mkApp4 (mkConst `TrackReference.Packed.pack)
      (mkConst `TrackReference.Packed.B) (mkConst `TrackReference.Packed.W)
      (mkConst `TrackReference.Packed.H) v
    let hr ← Packet.certify (key ++ `pack) (Packet.eq Packet.ints p r) (Packet.refl Packet.ints p)
    let d ← StatesMeta.put (key ++ `costs) (StatesMeta.debts [data]).reverse
    let g := mkApp2 (mkConst `TrackReference.BasisRows.costs) (mkConst `TrackReference.Packed.H) v
    let hg ← StatesMeta.equal (key ++ `costsEq) d g
    hw := mkApp4 (mkConst `TrackReference.BasisRows.pushShape) v tail hv hw
    hp := mkApp6 (mkConst `TrackReference.BasisRows.pushPack) v tail p ps hr hp
    hd := mkApp6 (mkConst `TrackReference.BasisRows.pushCosts) v tail d D hg hd
    tail := Packet.consE vec v tail
    ps := Packet.consE Packet.ints p ps
    D := Packet.consE vec d D
    Packet.note key t h
  let hl := Packet.refl (mkConst `Nat) (mkRawNatLit src.size)
  let hs ← Packet.certify (name ++ `shape)
    (Packet.eq bit (mkApp (mkConst `TrackReference.Packed.shape) R) (mkConst `Bool.true))
    (mkApp3 (mkConst `TrackReference.BasisRows.certifyShape) R hl hw)
  let rows ← Packet.define (name ++ `encoded) vec ps
  let d ← StatesMeta.put (name ++ `debt) (StatesMeta.debts src.toList)
  let x := mkApp2 (mkConst `TrackReference.BasisRows.weave) (mkConst `TrackReference.Packed.H) D
  let hx ← StatesMeta.equal (name ++ `woven) d x
  let _ ← Packet.certify (name ++ `ready)
    (mkApp3 (mkConst `TrackReference.Packed.Ready) R rows d)
    (mkApp8 (mkConst `TrackReference.BasisRows.makeReady) R rows d D hs hp hd hx)
  Packet.note (name ++ `ready) t h

end TrackReference.BasisRows
