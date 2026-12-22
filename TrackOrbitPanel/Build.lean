module
public import TrackOrbitPanel.Columns
import all TrackOrbitPanel.Columns
@[expose] public section


/-! Reconstruction of each buildMap result from checked columns. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackPanels (tab tab_zero tab_succ)
open TrackGrams (MapState mapInit mapStep buildRows)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Columns := ℕ → Column
abbrev Entries := ℕ → Vec

def summary (c : Columns) (k : ℕ) : ℕ × ℕ :=
  iter k (0,0) fun i s => (Nat.add s.1 (c i).span, high s.2 (c i).err)

def ofColumns (c : Columns) (k : ℕ) : PM :=
  let v := summary c k
  ⟨fun i => (c i).packed,fun i => ⟨0,(c i).shift⟩,v.1,Z.pos v.2⟩

def colTest (f : Entries) (n i : ℕ) (u : Column) := u.test (f i) n

private def partialMap (c : Columns) (j : ℕ) : MapState :=
  let v := summary c j
  ⟨none,(v.2:ℤ),tab (fun i => (c i).packed) j,v.1,tab (fun i => -((c i).shift:ℤ)) j⟩

private theorem nextMap {f : Entries} {g : ℕ → ℕ → I} {c : Columns} {n i : ℕ}
    (e : ∀ r<n,(f i r).asI=g i r) (h : ∀ r<n,ok (g i r)=true)
    (test : colTest f n i (c i)=true) :
    mapStep n g i (partialMap c i) = .yield (partialMap c (i+1)) := by
  obtain ⟨l,s,u,p⟩ := Column.checked test
  have E := column_eq e h (err:=((summary c i).2:ℤ)) (by omega)
  simp only [mapStep,partialMap,E,scan,p,s]
  simp only [l,u,summary,iter_succ,tab_succ,high_eq,Nat.cast_max]
  rfl

theorem build_exact {f : Entries} {g : ℕ → ℕ → I} {c : Columns} {n k : ℕ}
    (hn : 0<n) (hk : 0<k) (e : ∀ i<k,∀ r<n,(f i r).asI=g i r)
    (h : ∀ i<k,∀ r<n,ok (g i r)=true)
    (test : Rows.At (colTest f n) 0 k c) :
    buildMap n k g = some ((ofColumns c k).read n k) := by
  have init : mapInit k=partialMap c 0 := by
    simp [mapInit,partialMap,summary,iter_zero,tab_zero,Array.mkEmpty_eq]
  have loop : buildRows n k g = partialMap c k := by
    rw [buildRows,init]
    refine advanceZero _ _ _ ?_
    intro i hi
    exact nextMap (e i hi) (h i hi) (test i (Nat.zero_le _) hi)
  rw [TrackGrams.build_repr g hn hk,loop]
  simp [TrackGrams.finish,partialMap,ofColumns,PM.read]

end OrbitPanel

