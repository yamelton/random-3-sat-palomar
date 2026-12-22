module
public import TrackOrbitPanel.Word
import all TrackOrbitPanel.Word
@[expose] public section


/-! Array notation for correspondence proofs. Closed computation uses
functions of a natural index or packed words. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackPanels (tab tab_succ tab_get tab_zero)
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

variable {α β : Type} {n : ℕ}

@[simp] theorem tab_size (f : ℕ → α) (n : ℕ) : (tab f n).size=n := Array.size_ofFn

theorem tab_ext [Inhabited α] {a : Array α} {f : ℕ → α}
    (sz : a.size=n) (h : ∀ i<n,a[i]! = f i) : a = tab f n := by
  apply Array.ext
  · rw [tab_size,sz]
  · intro i hi _
    rw [← getElem!_pos a i hi,h i (by omega)]
    unfold tab
    erw [Array.getElem_ofFn]

theorem tab_congr {f g : ℕ → α} (e : ∀ i<n,f i=g i) : tab f n=tab g n := by
  unfold tab
  congr 1
  funext i
  exact e i i.isLt

theorem tab_map {f : ℕ → α} {g : α → β} {h : ℕ → β} (eq : ∀ i<n,g (f i)=h i) :
    (tab f n).map g = tab h n := by
  apply Array.ext
  · simp
  · intro i hi _
    have lt : i<n := by simpa using hi
    unfold tab
    erw [Array.getElem_map,Array.getElem_ofFn,Array.getElem_ofFn]
    exact eq i lt

theorem tab_mapIdx {f : ℕ → α} {g : ℕ → α → β} {h : ℕ → β} (eq : ∀ i<n,g i (f i)=h i) :
    (tab f n).mapIdx g = tab h n := by
  apply Array.ext
  · simp
  · intro i hi _
    have lt : i<n := by simpa using hi
    unfold tab
    erw [Array.getElem_mapIdx,Array.getElem_ofFn,Array.getElem_ofFn]
    exact eq i lt

theorem tab_all {f : ℕ → α} {p : α → Bool} (h : ∀ i<n,p (f i)=true) :
    (tab f n).all p = true := by
  apply Array.all_eq_true'.mpr
  intro x hx
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp hx
  unfold tab
  erw [Array.getElem_ofFn]
  exact h i (by simpa using lt)

theorem tab_back [Inhabited α] (f : ℕ → α) (hn : 0<n) :
    (tab f n).back! = f (n-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [tab_succ]

theorem tab_each {f : ℕ → α} {g : ℕ → α} (p : α → Bool) (h : ∀ i<n,f i=g i) :
    (tab f n).all p=(tab g n).all p := by rw [tab_congr h]

end OrbitPanel


