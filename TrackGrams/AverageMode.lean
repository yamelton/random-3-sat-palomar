module
public import TrackGrams.AverageProof
import all TrackGrams.AverageProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def gridIntegral (n d : ℕ) :=
  (features n d).map (fun r => r.mapIdx (fun i a => overNat a (i+1)))

theorem integral_size (n d : ℕ) : (gridIntegral n d).size=d :=
  Array.size_map.trans Array.size_ofFn

theorem integral_get (n : ℕ) {d r : ℕ} (h : r<d) :
    (gridIntegral n d)[r]! = coeffAt n r := by
  rw [gridIntegral,get_map _ (h.trans_eq (show (features n d).size=d from Array.size_ofFn).symm)]
  simp only [features,get_ofFn _ h,coeffAt,featureAt]

theorem primitive_size (n d j : ℕ) : (primitiveRows (gridIntegral n d) j).size=d :=
  Array.size_map.trans (integral_size n d)

theorem primitive_get (n j : ℕ) {d r : ℕ} (h : r<d) :
    (primitiveRows (gridIntegral n d) j)[r]! = primitive (coeffAt n r) (rat j mesh) := by
  rw [primitiveRows,get_map _ (h.trans_eq (integral_size n d).symm),integral_get _ h]

theorem get_mapIdx {α β : Type} [Inhabited α] [Inhabited β]
    (f : ℕ → α → β) {a : Array α} {i : ℕ} (h : i < a.size) :
    (a.mapIdx f)[i]! = f i a[i]! := by
  rw [getElem!_pos (a.mapIdx f) i (by rwa [Array.size_mapIdx]),Array.getElem_mapIdx,getElem!_pos a i h]

theorem average_rows_eq (n d j : ℕ) :
    averageRows (primitiveRows (gridIntegral n d) j) (primitiveRows (gridIntegral n d) (j+1)) =
      row (fun r => averageAt n r j) d := by
  let a := primitiveRows (gridIntegral n d) j
  let b := primitiveRows (gridIntegral n d) (j+1)
  have S : (averageRows a b).size=d := Array.size_mapIdx.trans (primitive_size _ _ _)
  refine arr_eq (S.trans (row_size _ _).symm) ?_
  intro r hr
  have H := hr.trans_eq S
  have K : r<b.size := H.trans_eq (primitive_size _ _ _).symm
  rw [averageRows,get_mapIdx _ K]
  rw [primitive_get _ _ H,primitive_get _ _ H,row_get _ H]
  simp only [averageAt,Nat.cast_add,Nat.cast_one]

theorem mode_average_eq (n d cells : ℕ) :
    modeAverages n d cells = row (fun j => row (fun r => averageAt n r j) d) cells := by
  have S : (modeAverages n d cells).size=cells := Array.size_ofFn
  refine arr_eq (S.trans (row_size _ _).symm) ?_
  intro j hj
  have H := hj.trans_eq S
  simp only [modeAverages,get_ofFn _ H,get_ofFn _ (show j<cells+1 by omega),
    get_ofFn _ (show j+1<cells+1 by omega),row_get _ H]
  exact average_rows_eq n d j

theorem SignedBox.valid {x : SignedBox} (h : x.lo≤x.hi) : ok x.value=true := by
  have K : ok x.magnitude=true := decide_eq_true (Int.ofNat_le.mpr h)
  cases E : x.negative
  · rw [SignedBox.value,E]; exact K
  · rw [SignedBox.value,E]; exact ok_neg K

theorem AveragesOK.mode {f : ℕ → ℕ → ℕ → SignedBox} (h : AveragesOK f)
    {n d cells : ℕ} (hn : n<8) (hd : d≤17) (hc : cells≤768) :
    modeAverages n d cells = row (fun j => row (fun r => (f n j r).value) d) cells ∧
    (modeAverages n d cells).all (·.all ok)=true := by
  rw [mode_average_eq]
  have A : row (fun j => row (fun r => averageAt n r j) d) cells =
      row (fun j => row (fun r => (f n j r).value) d) cells := by
    refine arr_eq ((row_size _ _).trans (row_size _ _).symm) ?_
    intro j hj
    have H := hj.trans_eq (row_size _ _)
    rw [row_get _ H,row_get _ H]
    refine arr_eq ((row_size _ _).trans (row_size _ _).symm) ?_
    intro r hr
    have K := hr.trans_eq (row_size _ _)
    rw [row_get _ K,row_get _ K]
    exact (h.good _ hn _ (H.trans_le hc) _ (K.trans_le hd)).1
  refine ⟨A,?_⟩
  rw [A]
  apply all_at
  intro j hj
  have H := hj.trans_eq (row_size _ _)
  rw [row_get _ H]
  apply all_at
  intro r hr
  have K := hr.trans_eq (row_size _ _)
  rw [row_get _ K]
  exact SignedBox.valid (h.good _ hn _ (H.trans_le hc) _ (K.trans_le hd)).2

end TrackGrams
