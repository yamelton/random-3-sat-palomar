module
public import SPAnalysis.ModeData
import all SPAnalysis.ModeData
public import SPAnalysis.PivotBoxes
import all SPAnalysis.PivotBoxes
@[expose] public section


noncomputable section
open scoped BigOperators
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

private theorem fold_encloses [Inhabited α] (xs : Array α) (f : I → α → I) (value : ℕ → ℝ)
    {start : I} {z : ℝ} (h0 : start.Contains z)
    (step : ∀ i<xs.size,∀ (a : I) (s : ℝ), a.Contains s → (f a xs[i]!).Contains (s+value i)) :
    (xs.foldl f start).Contains (z+∑ i ∈ Finset.range xs.size,value i) := by
  apply Array.foldl_induction (motive:=fun i (a : I) => a.Contains (z+∑ j ∈ Finset.range i,value j))
    (by simpa using h0)
  intro i a hs
  rw [Finset.sum_range_succ,←add_assoc]
  have h := step i.val i.isLt a _ hs
  rw [getElem!_pos xs i.val i.isLt] at h
  exact h

structure ModeValues where
  difference : ℝ
  gram : ℕ → ℕ → ℝ
  average : ℕ → ℕ → ℝ

structure ModeEncloses (m : ModeTerm) (v : ModeValues) (dim : ℕ) : Prop where
  difference : m.diff.Contains v.difference
  gram : ∀ r<dim,∀ c≤r,m.gram[triangle r c]!.Contains (v.gram r c)
  bound : ∀ j< m.cells.size,ok m.cells[j]!.bound=true
  average : ∀ j< m.cells.size,∀ r<dim,m.cells[j]!.row[r]!.Contains (v.average j r)

def realContribution (m : ModeTerm) (v : ModeValues) (r c : ℕ) :=
  -(v.difference*v.gram r c) + ∑ j ∈ Finset.range m.cells.size,
    max 0 m.cells[j]!.bound.lower*v.average j r*v.average j c

private theorem mode_contains (m : ModeTerm) (v : ModeValues) (dim r c : ℕ) (rd : r<dim) (cr : c≤r)
    (h : ModeEncloses m v dim) {a : I} {z : ℝ} (ha : a.Contains z) :
    (addModeTerm r c a m).Contains (z+realContribution m v r c) := by
  have start := I.contains_sub ha (I.contains_mul h.difference (h.gram _ rd _ cr))
  have cd : c<dim := cr.trans_lt rd
  have total := fold_encloses m.cells (addCellTerm r c)
    (fun j => max 0 m.cells[j]!.bound.lower*v.average j r*v.average j c) start
    (fun j jlt a s hs => add_cell_entry hs (h.bound j jlt) (h.average j jlt r rd) (h.average j jlt c cd))
  simpa only [addModeTerm,realContribution,sub_eq_add_neg,add_assoc] using total

def realInitial (σ τ base : ℝ) (active : ℕ → ℝ) (r c : ℕ) :=
  if r=c then (σ-τ)/(active r*(r+1:ℕ))-base/(r+1:ℕ) else 0

private theorem initial_contains {s t base : I} {σ τ b : ℝ} (ss : s.Contains σ)
    (st : t.Contains τ) (sb : base.Contains b) (ds : Box) (d : ℕ → ℝ)
    (active : ∀ r<ds.size, ds[r]!.Contains (d r) ∧ 0<ds[r]!.lo) (r c : ℕ) (rd : r<ds.size) :
    (initialEntry s t base ds r c).Contains (realInitial σ τ b d r c) := by
  by_cases e : r=c
  · subst c
    simp only [initialEntry,realInitial,if_true]
    obtain ⟨hd,dp⟩ := active _ rd
    have pos : 0<(scale ds[r]! (r+1)).lo := by
      rw [scale,I.valid_of_contains hd]; change 0<ds[r]!.lo*((r+1:ℕ):ℤ)
      exact mul_pos dp (by exact_mod_cast Nat.succ_pos r)
    exact I.contains_sub (I.contains_divPos (I.contains_sub ss st) (I.contains_scale hd _) pos)
      (I.contains_overNat sb (Nat.succ_pos _))
  · simpa only [initialEntry,realInitial,if_neg e,zero,Int.cast_zero] using I.contains_whole 0

def realEntry (modes : Array ModeTerm) (values : ℕ → ModeValues) (σ τ b : ℝ) (d : ℕ → ℝ) (r c : ℕ) :=
  realInitial σ τ b d r c+∑ n ∈ Finset.range modes.size, realContribution modes[n]! (values n) r c

theorem checked_matrix_entry {s t base : I} {σ τ b : ℝ} (ss : s.Contains σ) (st : t.Contains τ) (sb : base.Contains b)
    (ds : Box) (d : ℕ → ℝ) (active : ∀ r<ds.size, ds[r]!.Contains (d r) ∧ 0<ds[r]!.lo)
    (modes : Array ModeTerm) (values : ℕ → ModeValues)
    (checks : ∀ n< modes.size,ModeEncloses modes[n]! (values n) ds.size)
    (r c : ℕ) (rd : r<ds.size) (cr : c≤r) :
    (checkedMatrix s t base ds modes)[triangle r c]!.Contains (realEntry modes values σ τ b d r c) := by
  rw [checkedMatrix,triangle_lookup _ _ _ _ rd cr]
  exact fold_encloses modes (addModeTerm r c) _ (initial_contains ss st sb ds d active r c rd)
    (fun n hn a z h => mode_contains _ _ _ _ _ rd cr (checks n hn) h)

theorem checked_matrix_positive {s t base floor result : I} {σ τ b : ℝ}
    (ss : s.Contains σ) (st : t.Contains τ) (sb : base.Contains b)
    (ds : Box) (d : ℕ → ℝ) (active : ∀ r<ds.size, ds[r]!.Contains (d r) ∧ 0<ds[r]!.lo)
    (modes : Array ModeTerm) (values : ℕ → ModeValues) (checks : ∀ n< modes.size,ModeEncloses modes[n]! (values n) ds.size)
    (floor0 : 0≤floor.hi) (pivot : leastPivot ds.size (checkedMatrix s t base ds modes) floor=some result)
    (v : Fin ds.size → ℝ) (nz : v≠0) :
    0<blockForm (fun r c : Fin ds.size => realEntry modes values σ τ b d (max r.val c.val) (min r.val c.val)) v := by
  apply leastPivot_sound floor0 _ _ _ _ _ pivot v nz
  · intro i j; rw [max_comm i.val j.val,min_comm i.val j.val]
  · intro i j ji
    have le : j.val ≤ i.val := ji
    simpa only [max_eq_left le,min_eq_right le] using
      checked_matrix_entry ss st sb ds d active modes values checks i.val j.val i.isLt le

end SPA.Global

