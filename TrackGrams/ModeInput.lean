module
public import TrackGrams.Fourier
import all TrackGrams.Fourier
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Trial where
  w : Work
  frame : Frame
  damping : DampingData
  packs : ℕ → ℕ → ℕ

def Trial.sn (e : Trial) (n : ℕ) := point (e.damping.atZero n)
def Trial.base (e : Trial) := e.sn 8
def Trial.bound (e : Trial) (n j : ℕ) :=
  digit (e.packs n (Nat.div j 64)) (Nat.mod j 64)
def Trial.values (e : Trial) (c : SpectralInput) (n : ℕ) :=
  row (fun j => nodeUpper c (e.w.node n j)) (e.w.len n+1)
def Trial.sums (e : Trial) (c : SpectralInput) :=
  e.w.tables.map (fun t => t.nodes.map (nodeUpper c))

structure Trial.OK (e : Trial) : Prop where
  work : e.w.OK
  scalars : ScalarGuard e.frame
  dims : e.frame.dim≤e.w.dim
  damping : DampingAgrees e.w.T e.w.book.nodes e.frame e.damping
  packs : ∀ n < 8, ∀ j < e.w.cells,
    rawBound (e.damping.atZero n) (e.damping.cell n j) (e.w.weight n j) = e.bound n j

structure Trial.CellOK (e : Trial) (n j : ℕ) (x : CellTerm) : Prop where
  bound : BoundOK x.bound (e.bound n j)
  row : x.row=e.w.vector n j

structure Trial.ModeOK (e : Trial) (n : ℕ) (m : ModeTerm) : Prop where
  diff : m.diff=sub (e.sn n) e.base
  gram : m.gram=e.w.gram n
  size : m.cells.size=e.w.cells
  cells : ∀ j < e.w.cells, e.CellOK n j m.cells[j]!

def Trial.ModesOK (e : Trial) (m : Array ModeTerm) :=
  m.size=8 ∧ ∀ n < 8, e.ModeOK n m[n]!

theorem Work.table_size (w : Work) : w.tables.size=9 := row_size _ _

theorem Work.table_get (w : Work) {n : ℕ} (h : n<9) :
    w.tables[n]! = w.mode n := row_get _ h

theorem Work.mode_nodes (w : Work) (n : ℕ) :
    (w.mode n).nodes=row (w.node n) (w.len n+1) := by
  simp only [Work.mode]
  split <;> rfl

theorem map_row {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → β) (g : ℕ → α) (n : ℕ) :
    (row g n).map f = row (fun i => f (g i)) n := by
  refine arr_eq (Array.size_map.trans ((row_size _ _).trans (row_size _ _).symm)) ?_
  intro i hi
  rw [Array.size_map] at hi
  have H := hi.trans_eq (row_size _ _)
  rw [get_map _ hi,row_get _ H,row_get _ H]

theorem Trial.sum_get (e : Trial) (c : SpectralInput) {n : ℕ} (h : n<9) :
    (e.sums c)[n]! = e.values c n := by
  have L : n < e.w.tables.size := h.trans_eq e.w.table_size.symm
  rw [Trial.sums,get_map _ L,e.w.table_get h,e.w.mode_nodes,map_row]
  rfl

theorem Trial.value_get (e : Trial) {c : SpectralInput} (v : e.frame.capsOK c=true)
    {n j : ℕ} (h : j < e.w.len n+1) :
    ∃ z, (e.values c n)[j]! = point z ∧ gapVal e.w.book.nodes e.frame n j=gap z := by
  rw [Trial.values,row_get _ h]
  exact gap_correct v _

theorem Trial.OK.zero_one {e : Trial} (h : e.OK) {c : SpectralInput}
    (v : e.frame.capsOK c=true) {n : ℕ} (hn : n<9) :
    dampingAtZero e.frame.sigma e.frame.tau e.frame.rate (e.values c n) = some (e.sn n) := by
  obtain ⟨z,V,G⟩ := e.value_get v (show 0<e.w.len n+1 by omega)
  have D := damp_correct h.scalars z
  have E := h.damping.atZero n hn
  rw [G] at E
  rw [dampingAtZero,V]
  change (do guard (ok (damp e.frame z)); return upperPt (damp e.frame z)) = _
  simp only [D.nn.valid,guard,if_true,pure_bind,D.pt,E]
  rfl

theorem Trial.OK.zeros {e : Trial} (h : e.OK) {c : SpectralInput}
    (v : e.frame.capsOK c=true) :
    tabulateM e.w.tables.size (fun n =>
      dampingAtZero e.frame.sigma e.frame.tau e.frame.rate (e.sums c)[n]!) = some (row e.sn 9) := by
  rw [e.w.table_size]
  apply tabulate_ok
  intro n hn
  rw [e.sum_get _ hn]
  exact h.zero_one v hn

end TrackGrams
