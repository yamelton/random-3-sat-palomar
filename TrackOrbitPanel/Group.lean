module
public import TrackOrbitPanel.Panel
import all TrackOrbitPanel.Panel
@[expose] public section


/-! Reconstruction of the list loop and its maximum entry depth. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackPanels (domain domains row count tab tab_succ tab_zero)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Cells := ℕ → Cell
def Depth (c : Cells) (n : ℕ) := iter n 0 fun i s => high s (c i).steps

def Suite (a : Model) (c : Cells) (k n : ℕ) := ∀ i<n,Finished a k i (c i)

theorem suite0 (a : Model) (c : Cells) (k : ℕ) : Suite a c k 0 := by simp [Suite]
theorem suiteNext (a : Model) (c : Cells) (k n : ℕ)
    (h : Suite a c k n) (r : Finished a k n (c n)) : Suite a c k (n+1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
  · exact h i lt
  · exact r

def exactCells (c : Cells) (k : ℕ) := ∀ i<count k,(c i).test (row k i)=true

private def getResult (m : OrbitMatrices) (k i : ℕ) :=
  (panelOrbit m (domain k i)).getD default

private def appendPanel (m : OrbitMatrices) (ds : Array Domain)
    (i : ℕ) (s : Array OrbitResult) : Option (ForInStep (Array OrbitResult)) := do
  let r ← panelOrbit m ds[i]!
  pure PUnit.unit
  return .yield (s.push r)

private theorem group_out (m : OrbitMatrices) (k : ℕ)
    (hf : panelFamily k=some (domains k))
    (hm : orbitMatrices=some m) (hk : 0<count k)
    (hs : ∀ i<count k,Passed m (domain k i)) :
    orbitGroup k 0 (count k) = some (tab (getResult m k) (count k)) := by
  let a := tab (getResult m k)
  have loop : forIn (m:=Option) [:count k] #[] (appendPanel m (domains k)) = some (a (count k)) := by
    have e : #[] = a 0 := (tab_zero _).symm
    rw [e]
    refine TrackPanels.runZero _ a _ ?_
    intro i hi
    obtain ⟨r,hp,_⟩ := hs i hi
    simp [appendPanel,a,tab_succ,TrackPanels.domain_get hi,hp,getResult]
  have guardOK : (decide (count k>0) && decide (0+count k≤(domains k).size))=true := by
    have sz : (domains k).size=count k := Array.size_ofFn
    simp [sz,hk]
  simp only [orbitGroup,hf,Option.bind_eq_bind,Option.bind_some,guardOK,hm]
  change ((forIn (m:=Option) [0:0+count k] #[] (appendPanel m (domains k))) >>= pure) = _
  rw [Nat.zero_add,loop]
  rfl

private theorem depth_eq (m : OrbitMatrices) {c : Cells} {k : ℕ}
    (hc : exactCells c k) (hs : ∀ i<count k,Passed m (domain k i))
    {n : ℕ} (hn : n≤count k) :
    (tab (getResult m k) n).foldl (fun s r => max s r.entry) 0 = Depth c n := by
  induction n with
  | zero => simp [Depth,iter_zero]
  | succ n ih =>
    obtain ⟨r,hr,e⟩ := hs n hn
    rw [tab_succ,Array.foldl_push,ih (by omega)]
    have q : (getResult m k n).entry = (c n).steps := by
      simp only [getResult,hr,Option.getD_some,e,Cell.steps_eq (hc n hn)]
    rw [q,Depth,Depth,iter_succ,high_eq]

theorem Suite.certifies {a : Model} (ha : a.Exact) {c : Cells} {k : ℕ}
    (hk : TrackPanels.Valid k) (hc : exactCells c k) {depth : ℕ}
    (hd : Depth c (count k)=depth) (h : Suite a c k (count k)) :
    certifiedOrbits k (count k) depth = true := by
  have pos : 0<count k := by rcases hk.small with rfl|rfl <;> decide
  have hs : ∀ i<count k,Passed a.matrices.read (domain k i) :=
    fun i hi => (h i hi).passed ha hk.small (hc i hi)
  have grp := group_out a.matrices.read k hk.family ha.matrices pos hs
  have e := (depth_eq a.matrices.read hc hs le_rfl).trans hd
  simp [certifiedOrbits,grp,tab_size]
  simpa only [tab_size] using e

end OrbitPanel

