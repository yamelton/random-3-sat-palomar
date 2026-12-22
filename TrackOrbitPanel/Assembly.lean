module
public import TrackOrbitPanel.Build
import all TrackOrbitPanel.Build
public import TrackOrbitPanel.High
import all TrackOrbitPanel.High
@[expose] public section


/-! Reconstruction of all six maps, the tail and the two error tables. -/
namespace OrbitPanel
open SPA SPA.Global SPA.Global.Reference
open TrackPanels (tab)
open TrackGrams (refTables errBox assembled)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev LowData := ℕ → LowRow

def coeff (d : LowData) (j i : ℕ) := (d i).a.get j
def curvature (d : LowData) (j i : ℕ) := (d i).c.get j
def weight (d : LowData) (j i : ℕ) := (d j).w.get i
def absCoeff (d : LowData) (j i : ℕ) := (coeff d j i).abs
def absWeight (d : LowData) (j i : ℕ) := (weight d j i).abs
def jacobian (d : LowData) (j i : ℕ) :=
  (weight d j (Nat.div i 24)).mul (coeff d (Nat.mod i 24) j)

structure Six where
  a : Columns
  b : Columns
  c : Columns
  w : Columns
  x : Columns
  j : Columns

structure Six.Valid (c : Six) (d : LowData) : Prop where
  a : Rows.At (colTest (coeff d) 1235) 0 64 c.a
  b : Rows.At (colTest (absCoeff d) 1235) 0 64 c.b
  curvatureOk : Rows.At (colTest (curvature d) 1235) 0 64 c.c
  w : Rows.At (colTest (weight d) 64) 0 1235 c.w
  x : Rows.At (colTest (absWeight d) 64) 0 1235 c.x
  j : Rows.At (colTest (jacobian d) 1536) 0 1235 c.j

def catalogue (b : Basis) (d : LowData) (v : ℕ → R) (c : Six) : Matrices :=
  ⟨ofColumns c.a 64,ofColumns c.b 64,ofColumns c.c 64,
    fun i => Z.pos (d i).tail,
    ofColumns c.w 1235,ofColumns c.x 1235,ofColumns c.j 1235,
    fun n r => v (Nat.add (Nat.mul n 64) r),remainder b⟩

def LowData.Correct (d : LowData) := ∀ i<1235,LowRow.Correct i (d i)

theorem low_ok {b : Basis} (hb : b.Exact) (D : TrackGrams.Data)
    {d : LowData} (h : Rows.At (LowRow.test b) 0 1235 d) : LowData.Correct d :=
  fun i hi => LowRow.checked hb D hi (h i (Nat.zero_le _) hi)

private theorem tails_eq {d : LowData} (hd : LowData.Correct d) :
    nodes.map (fun v => (toGrid v.tail).hi) =
      tab (fun i => (Z.pos (d i).tail).val) 1235 := by
  refine tab_ext (by rw [Array.size_map,TrackGrams.nodes_size]) ?_
  intro i hi
  rw [TrackGrams.get_map _ (hi.trans_eq TrackGrams.nodes_size.symm),Z.val_pos]
  exact (hd i hi).2.symm

private theorem higher_eq {b : Basis} (hb : b.Exact) (D : TrackGrams.Data)
    {v : ℕ → R} (e : Rows.At (highTest b) 0 1216 v) :
    refTables.map (·.high) = tab (fun n => tab (fun r => (v (Nat.add (Nat.mul n 64) r)).asI) 64) 19 := by
  refine tab_ext (by rw [Array.size_map,TrackGrams.tables_size]) ?_
  intro n hn
  rw [TrackGrams.get_map _ (hn.trans_eq TrackGrams.tables_size.symm),TrackGrams.table_high _ hn]
  refine tab_ext (show (highRow n).size=64 from Array.size_ofFn) ?_
  intro r hr
  exact (highTest_eq hb D e hn hr).symm

private theorem remn_eq {b : Basis} (hb : b.Exact) :
    errBox.map (fun v => (toGrid v).hi) = tab (fun r => (remainder b r).val) 64 := by
  have E : errBox.size=64 := by rw [errBox,Array.size_map,hb.t.size]
  refine tab_ext (by rw [Array.size_map,E]) ?_
  intro r hr
  rw [TrackGrams.get_map _ (hr.trans_eq E.symm),errBox,
    TrackGrams.get_map _ (hr.trans_eq hb.t.size.symm)]
  exact (remainder_eq hb hr).symm

theorem catalogue_eq {b : Basis} (hb : b.Exact) (D : TrackGrams.Data)
    {d : LowData} (hd : LowData.Correct d)
    {v : ℕ → R} (e : Rows.At (highTest b) 0 1216 v) {c : Six} (hc : c.Valid d) :
    orbitMatrices=some (catalogue b d v c).read := by
  have A (i : ℕ) (hi : i<64) (r : ℕ) (hr : r<1235) :
      (coeff d i r).asI=refA i r := ((hd r hr).1 i hi).1
  have C (i : ℕ) (hi : i<64) (r : ℕ) (hr : r<1235) :
      (curvature d i r).asI=refC i r := ((hd r hr).1 i hi).2.1
  have W (i : ℕ) (hi : i<1235) (r : ℕ) (hr : r<64) :
      (weight d i r).asI=refW i r := ((hd i hi).1 r hr).2.2
  have B (i : ℕ) (hi : i<64) (r : ℕ) (hr : r<1235) :
      (absCoeff d i r).asI=absI (refA i r) := by rw [absCoeff,R.abs_eq,A i hi r hr]
  have X (i : ℕ) (hi : i<1235) (r : ℕ) (hr : r<64) :
      (absWeight d i r).asI=absI (refW i r) := by rw [absWeight,R.abs_eq,W i hi r hr]
  have J (i : ℕ) (hi : i<1235) (r : ℕ) (hr : r<1536) :
      (jacobian d i r).asI=refJ i r := by
    change ((weight d i (r/24)).mul (coeff d (r%24) i)).asI=_
    rw [R.mul_eq,W _ hi _ (by omega),A _ (by omega) _ hi,refJ]
  have a := build_exact (by decide : 0<1235) (by decide : 0<64) A
    (fun _ hi _ hr => (D.ref_bounds hr hi).1.1) hc.a
  have b' := build_exact (by decide : 0<1235) (by decide : 0<64) (g:=fun j i => absI (refA j i)) B
    (fun _ hi _ hr => (D.ref_bounds hr hi).1.absolute.1) hc.b
  have c' := build_exact (by decide : 0<1235) (by decide : 0<64) C
    (fun _ hi _ hr => (D.ref_bounds hr hi).2.1.1) hc.curvatureOk
  have w := build_exact (by decide : 0<64) (by decide : 0<1235) W
    (fun _ hi _ hr => (D.ref_bounds hi hr).2.2.1) hc.w
  have x := build_exact (by decide : 0<64) (by decide : 0<1235) (g:=fun j i => absI (refW j i)) X
    (fun _ hi _ hr => (D.ref_bounds hi hr).2.2.absolute.1) hc.x
  have j := build_exact (by decide : 0<1536) (by decide : 0<1235) J
    (fun _ hi _ hr => (D.ref_product hi hr).1) hc.j
  rw [D.orbit_repr,TrackGrams.byReference]
  simp only [a,b',c',w,x,j,Option.bind_eq_bind,Option.bind_some,assembled,
    tails_eq hd,higher_eq hb D e,remn_eq hb]
  rfl

end OrbitPanel

