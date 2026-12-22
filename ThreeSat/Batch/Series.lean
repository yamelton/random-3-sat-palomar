module
public import SatSchur
import all SatSchur
public import ThreeSat.Discount.Charge
import all ThreeSat.Discount.Charge
public import ThreeSat.Linear.Check
import all ThreeSat.Linear.Check
@[expose] public section


/-! Interpretation of the cached columns. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Batch

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure


theorem lookup_eq {α : Type} [Inhabited α] {T : Array α} {i : ℕ} (hi : i < T.size) :
    Phase.lookup T i = T[i] := by simp [Phase.lookup,Array.getD,hi]

theorem lookup_map {α β : Type} [Inhabited α] [Inhabited β]
    {T : Array α} {i : ℕ} (hi : i < T.size) (f : α → β) :
    Phase.lookup (T.map f) i = f (Phase.lookup T i) := by
  rw [lookup_eq (by simpa using hi : i < (T.map f).size),Array.getElem_map,lookup_eq hi]

theorem size_arr {α : Type} (n : ℕ) (f : ℕ → α) : (Phase.arr n f).size = n :=
  Array.size_ofFn

theorem series_size (z : CBox) (m : ℕ) : (series z m).size = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [series,Array.size_push,ih]

theorem saved (z : CBox) {n m : ℕ} (hn : n ≤ m) :
    Phase.lookup (series z m) n = Weights.col z n := by
  induction m generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n; rfl
  | succ m ih =>
    rw [series]
    have he {α : Type} [Inhabited α] (v : Array α) (a : α) (hv : v.size=m+1) :
        Phase.lookup (v.push a) (m+1) = a := by
      rw [← hv,lookup_eq (by simp : v.size < (v.push a).size),Array.getElem_push_eq]
    by_cases h : n=m+1
    · subst n
      rw [he _ _ (series_size _ _),ih (le_refl m)]
      rfl
    have hh : n < (series z m).size := by rw [series_size]; omega
    rw [lookup_eq (by simp [series_size]; omega : n < (Array.push (series z m)
      (((⟨Box.int m,0⟩ - z)*Phase.lookup (series z m) m).div (m+1))).size),
      Array.getElem_push_lt hh,← lookup_eq,ih (by omega)]

def select (b : Bool) (z : ℂ) := if b then z.im else z.re

theorem axis_ok {z : ℂ} {v : CBox} (h : Has v z) (b : Bool) :
    Holds (axis b v) (select b z) := by cases b; exact h.1; exact h.2

theorem axis_scaled {z : ℂ} {v : CBox} {w : ℝ} {a : Box}
    (h : Has v z) (hw : Holds a w) (b : Bool) :
    Holds (axis b ⟨a*v.re,a*v.im⟩) (w*select b z) := by
  cases b; exact hw.mul h.1; exact hw.mul h.2

theorem term_source (a : Bool) (p : Key) {m : ℕ} (hm : m < orders a) :
    Phase.lookup (term a p).src m = values a 20 p m := by
  simp only [term,Phase.get _ hm,values]
  exact saved _ (by split <;> omega)

theorem term_scale (a : Bool) (p : Key) {m : ℕ} (hm : m < orders a) :
    Phase.lookup (term a p).scaled m =
      ⟨wt a 20 p*(values a 20 p m).re,wt a 20 p*(values a 20 p m).im⟩ := by
  have hh : m < (term a p).src.size := by simpa only [term,size_arr]
  change Phase.lookup ((term a p).src.map _) m = _
  rw [lookup_map hh,term_source _ _ hm]

end ThreeSat.Batch
