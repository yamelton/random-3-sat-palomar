module
public import SPAnalysis.CheckedOddSeries
import all SPAnalysis.CheckedOddSeries
@[expose] public section


noncomputable section
namespace SPA

theorem bounded_range {A : Type} (N : ℕ) (P : ℕ → A → Prop) (step : ℕ → A → A) (start : A)
    (init : P 0 start) (go : ∀ j<N, ∀ a,P j a → P (j+1) (step j a)) :
    P N (forIn (m:=Id) [:N] start fun j a => .yield (step j a)) := by
  let Q (j : ℕ) (a : A) := j≤N → P j a
  have next (j : ℕ) (a : A) (q : Q j a) : Q (j+1) (step j a) :=
    fun bound => go j (by omega) a (q (by omega))
  have h := I.nat_range_invariant Q step next 0 N start (fun _ => init)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using h (by omega)

private def columnPass (N : ℕ) (start : Array I) (term : ℕ → I) : Array I :=
  forIn (m:=Id) [:N] start fun j a => .yield (a.modify j (add · (term j)))

private theorem column_at (N : ℕ) (a : Array I) (size : a.size=N) (term : ℕ → I) :
    (columnPass N a term).size=N ∧ ∀ j<N,(columnPass N a term)[j]! = add a[j]! (term j) := by
  let P (i : ℕ) (out : Array I) := out.size=N ∧ ∀ j<N, out[j]! = if j < i then add a[j]! (term j) else a[j]!
  have go (i : ℕ) (_ : i<N) (b : Array I) (p : P i b) : P (i+1) (b.modify i (add · (term i))) := by
    refine ⟨by simp [p.1],?_⟩
    intro j hj
    have index : j<b.size := by simpa [p.1] using hj
    have ix : j<(b.modify i (add · (term i))).size := by simpa using index
    rw [getElem!_pos _ j ix,Array.getElem_modify ix,←getElem!_pos b j index,p.2 j hj]
    by_cases eqn : i=j
    · subst i; simp
    · simp [eqn,show (j < i+1) ↔ j < i by omega]
  have h : P N (columnPass N a term) := bounded_range N P _ a ⟨size,by simp⟩ go
  exact ⟨h.1,fun j hj => by simpa [hj] using h.2 j hj⟩

/-- The same nested array updates as in the two endpoint Fourier loops. -/
def sumColumns (count width : ℕ) (term : ℕ → ℕ → I) : Array I :=
  forIn (m:=Id) [:count] (Array.replicate width zero) fun i a => .yield (columnPass width a (term i))

theorem sum_columns_contains (count width : ℕ) (box : ℕ → ℕ → I) (value : ℕ → ℕ → ℝ)
    (term : ∀ i<count,∀ j<width,(box i j).Contains (value i j)) :
    (sumColumns count width box).size=width ∧ ∀ j<width,(sumColumns count width box)[j]!.Contains
      (∑ i ∈ Finset.range count,value i j) := by
  let P (i : ℕ) (a : Array I) := a.size=width ∧ ∀ j<width,a[j]!.Contains (∑ d ∈ Finset.range i,value d j)
  have init : P 0 (Array.replicate width zero) := by
    refine ⟨by simp,?_⟩
    intro j hj
    simpa [getElem!_pos,Array.size_replicate,hj,zero] using I.contains_whole 0
  have go (i : ℕ) (hi : i<count) (a : Array I) (p : P i a) : P (i+1) (columnPass width a (box i)) := by
    obtain ⟨size,entry⟩ := column_at width a p.1 (box i)
    refine ⟨size,?_⟩; intro j hj
    rw [entry j hj,Finset.sum_range_succ]
    exact I.contains_add (p.2 j hj) (term i hi j hj)
  exact bounded_range count P _ _ init go

end SPA
