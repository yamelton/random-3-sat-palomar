module
public import TrackPower.Moments
import all TrackPower.Moments
@[expose] public section


namespace TrackPower.Moment
open ThreeSat Packet Enclosure Reference Prior Radar

abbrev Vector := ℕ × List Q
def column (L : Atoms) (m : Mark) : Vector := (m.degree,rawVec L m.degree)
def row (L : Atoms) (k : ℕ) : Vector := (k,wtVec L k)

def entry (a b : Vector) : Ends := capped (a.1+b.1) (prod a.2 b.2)
def line (v : List Vector) (x : Vector) : List Ends := v.map (entry x)
def materialize (t : List Ends) := (t.map Ends.val).toArray
def restore (polar : List Ends) (diag : List (List Ends)) : PriorTable :=
  ⟨materialize polar,(diag.map materialize).toArray⟩

theorem grev {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → α)
    (i : ℕ) (h : i < n) : get (arr n f) i = f i := by
  simp [Radar.get,arr,Array.getD_eq_getD_getElem?,h]

theorem arr_list {α : Type} (N : Nodes) (f : ℕ → α) (g : Mark → α)
    (he : ∀ i, i < N.size → f i = g (read N i)) :
    arr N.size f = (N.toList.map g).toArray := by
  apply Array.ext
  · simp [arr]
  intro i hi _
  have h : i < N.size := by simpa [arr] using hi
  simp [arr,he i h,Packet.read,Array.getD_eq_getD_getElem?,h]

theorem lt_read (M : Nodes) (h : valid M.toList = true) (j : ℕ) (hj : j < M.size) :
    (read M j).degree < 2^62 := by
  have hm : read M j ∈ M.toList := by
    have hh := List.getElem_mem (l:=M.toList) (n:=j) (by simpa using hj)
    simpa [Packet.read,Array.getD_eq_getD_getElem?,hj] using hh
  have hl := List.all_eq_true.mp h (read M j) hm
  rw [Nat.ble_eq] at hl
  omega

def orig (L : Atoms) (M : Nodes) (n : ℕ) :=
  let y := arr M.size fun j => Prior.raw (singles L) (read M j).degree
  let x := scaled (singles L) n
  arr M.size fun j => clamp (n+(read M j).degree) (Prior.combine x (get y j))

def code (L : Atoms) (M : Nodes) (n : ℕ) :=
  line (M.toList.map (column L)) (row L n)

theorem line_eq (L : Atoms) (M : Nodes) (hv : valid M.toList = true)
    (k : ℕ) (hk : k < 2^62) : orig L M k = materialize (code L M k) := by
  simp only [orig,materialize,code,line,List.map_map,Function.comp_def]
  apply arr_list M
  intro i hi
  simp only [grev _ _ i hi,entry,row,column,as_capped,as_prod,wt_eq _ _ hk,
    raw_eq _ _ (lt_read M hv i hi)]

theorem restored (L : Atoms) (N M : Nodes) (hn : valid N.toList = true)
    (hm : valid M.toList = true) :
    table (singles L) N M =
      restore (code L M 1) (N.toList.map (fun m => code L M m.degree)) := by
  change PriorTable.mk (orig L M 1) (arr N.size fun i => orig L M (read N i).degree) = _
  unfold restore
  rw [line_eq _ _ hm 1 (by decide),List.map_map]
  apply congrArg (PriorTable.mk _)
  apply arr_list N
  intro i hi
  exact line_eq _ _ hm _ (lt_read N hn i hi)

def cols := right.toList.map (column atoms)
def rows := left.toList.map (fun m => row atoms m.degree)
def pole := row atoms 1

theorem initial_eq :
    initial = restore (line cols pole) (rows.map (line cols)) := by
  rw [initial,restored _ _ _ (by decide +kernel) (by decide +kernel)]
  simp only [code,cols,pole,rows,List.map_map,Function.comp_def]

end TrackPower.Moment
