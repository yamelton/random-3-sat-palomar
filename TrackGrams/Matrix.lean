module
public import TrackGrams.Flatten
import all TrackGrams.Flatten
public import TrackGrams.BuildMap
import all TrackGrams.BuildMap
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 100000
set_option maxRecDepth 8192

def errTerm (h : ℕ) := add (scale aliasFactor (20*(h+14))) (rat 1 (10^13))

def errBox := orders.map errTerm

theorem Data.err_ok (D : Data) (h : ℕ) : ok (errTerm h)=true ∧ 0 ≤ (errTerm h).lo := by
  have ha := D.unpack.1.1.1.2
  have pos := D.unpack.1.1.2
  let k := 20*(h+14)
  have cs := I.valid_of_contains (I.contains_scale (lower_ok ha) k)
  have cq : ok (rat 1 (10^13))=true := by decide
  refine ⟨ok_add cs cq,?_⟩
  change 0 ≤ (add (scale aliasFactor k) (rat 1 (10^13))).lo
  simp only [add,cs,cq,Bool.true_and,if_true]
  simp only [scale,ha,if_true]
  exact add_nonneg (mul_nonneg pos (by omega)) (by decide)

theorem Data.err_guard (D : Data) : (errBox.all fun e => ok e && 0≤e.lo)=true := by
  refine all_at ?_
  intro i hi
  rw [errBox,get_map _ (show i < orders.size by simpa [errBox] using hi)]
  have H := D.err_ok orders[i]!
  exact Bool.and_eq_true_iff.mpr ⟨H.1,decide_eq_true H.2⟩

def assembled (a b c d e f : PackedMap) : OrbitMatrices :=
  ⟨a,b,c,nodes.map (fun v => (toGrid v.tail).hi),d,e,f,
    refTables.map (·.high),errBox.map (fun v => (toGrid v).hi)⟩

theorem gr_upper {x : I} (h : ok x = true) :
    x.hi ≤ (toFine (grPoint (toGrid x).hi)).hi := (grid_encloses h).2

theorem Data.other (D : Data) (a b c d e f : PackedMap) :
    otherTest (assembled a b c d e f)=true := by
  simp only [otherTest,assembled,Array.size_map,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨nodes_size,tables_size,?_⟩,List.all_eq_true.mpr ?_⟩,List.all_eq_true.mpr ?_⟩,
    List.all_eq_true.mpr ?_⟩
  · rw [errBox,Array.size_map,D.orders_size]
  · intro i hi
    have H := List.mem_range.mp hi
    have v : i < nodes.size := H.trans_eq nodes_size.symm
    simp only [get_map (a:=nodes) (fun v => (toGrid v.tail).hi) v]
    have V : ok nodes[i]!.tail=true := by
      rw [nodes,get_ofFn _ H]
      exact (tail_valid _ _).1
    exact Bool.and_eq_true_iff.mpr ⟨V,decide_eq_true (gr_upper V)⟩
  · intro n hn
    have H := List.mem_range.mp hn
    unfold modeTest
    apply List.all_eq_true.mpr
    intro r hr
    have R := List.mem_range.mp hr
    simp only [get_map (a:=refTables) (·.high) (H.trans_eq tables_size.symm),table_high _ H,fineInside,Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨high_valid _ _ R,grid_encloses (high_valid _ _ R)⟩
  · intro r hr
    have R := List.mem_range.mp hr
    have M : r < orders.size := D.orders_size.symm ▸ R
    have E : r < errBox.size := by simpa [errBox] using M
    simp only [get_map (a:=errBox) (fun v => (toGrid v).hi) E,decide_eq_true_eq]
    simp only [errBox,get_map (a:=orders) errTerm M]
    exact gr_upper (D.err_ok _).1

def byReference : Option OrbitMatrices := do
  let a ← buildMap 1235 64 refA
  let b ← buildMap 1235 64 (fun j i => absI (refA j i))
  let c ← buildMap 1235 64 refC
  let d ← buildMap 64 1235 refW
  let e ← buildMap 64 1235 (fun j i => absI (refW j i))
  let f ← buildMap 1536 1235 refJ
  return assembled a b c d e f

theorem Data.orbit_repr (D : Data) : orbitMatrices = byReference := by
  have O := D.unpack.1.1.1.1.1.1
  unfold orbitMatrices
  simp only [D.tables_eq,flatten_eq,O,tables_guard,nodes_guard,guard,
    if_true,pure_bind,show (64:ℕ)*24=1536 by decide]
  have E := D.err_guard
  unfold errBox errTerm at E
  simp only [E,if_true,pure_bind,nodes_size]
  rfl

theorem Data.certifies (D : Data) : ∀ j : Fin 7, certified j=true := by
  obtain ⟨a,ha,ta⟩ := build_checked (rows:=1235) (cols:=64) (f:=refA) (by decide) (by decide)
    (fun j hj i hi => (D.ref_bounds hi hj).1.weaken (by decide))
  obtain ⟨b,hb,tb'⟩ := build_checked (rows:=1235) (cols:=64) (f:=fun j i => absI (refA j i))
    (by decide) (by decide) (fun j hj i hi => (D.ref_bounds hi hj).1.absolute.weaken (by decide))
  obtain ⟨c,hc,tc⟩ := build_checked (rows:=1235) (cols:=64) (f:=refC) (by decide) (by decide)
    (fun j hj i hi => (D.ref_bounds hi hj).2.1.weaken (by decide))
  obtain ⟨d,hd,td⟩ := build_checked (rows:=64) (cols:=1235) (f:=refW) (by decide) (by decide)
    (fun j hj i hi => (D.ref_bounds hj hi).2.2.weaken (by decide))
  obtain ⟨e,he,te⟩ := build_checked (rows:=64) (cols:=1235) (f:=fun j i => absI (refW j i))
    (by decide) (by decide) (fun j hj i hi => (D.ref_bounds hj hi).2.2.absolute.weaken (by decide))
  obtain ⟨f,hf,tf⟩ := build_checked (rows:=1536) (cols:=1235) (f:=refJ) (by decide) (by decide)
    (fun j hj i hi => D.ref_product hj hi)
  have H : orbitMatrices=some (assembled a b c d e f) := by
    rw [D.orbit_repr,byReference]
    simp only [ha,hb,hc,hd,he,hf,Option.bind_eq_bind,Option.bind_some]
    rfl
  intro j
  rw [certified,H]
  change audit (assembled a b c d e f) j.val=true
  have e7 : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 := by omega
  rcases e7 with q|q|q|q|q|q|q <;> rw [q]
  · exact ta
  · exact tb'
  · exact tc
  · exact td
  · exact te
  · exact tf
  · exact D.other a b c d e f

theorem sufficient (D : Data) : decide (∀ j : Fin 7, certified j=true) = true :=
  decide_eq_true D.certifies

#print axioms sufficient

end TrackGrams
