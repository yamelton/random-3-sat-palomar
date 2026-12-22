module
public import SPAnalysis.TrialMarks
import all SPAnalysis.TrialMarks
public import SPAnalysis.ColumnLoops
import all SPAnalysis.ColumnLoops
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA
set_option maxRecDepth 8000

/-- The amplitude vector at the start of mode n in the endpoint executable. -/
def modeMass (ms : Array Mark) : ℕ → Array I
  | 0 => ms.map (·.weight)
  | n+1 => (modeMass ms n).mapIdx fun i v => mul v ms[i]!.root

private theorem mass_size (ms : Array Mark) (n : ℕ) : (modeMass ms n).size=ms.size := by
  induction n with
  | zero => simp [modeMass]
  | succ _ ih => simp [modeMass,ih]

private theorem mass_at (ms : Array Mark) (i : ℕ) (hi : i< ms.size) (w v : ℝ)
    (wt : ms[i]!.weight.Contains w) (rt : ms[i]!.root.Contains v) (n : ℕ) :
    (modeMass ms n)[i]!.Contains (w*v^n) := by
  induction n with
  | zero => simpa [modeMass,getElem!_pos,Array.size_map,hi] using! wt
  | succ n ih =>
    have lt : i<(modeMass ms n).size := by rwa [mass_size]
    have e : (modeMass ms (n+1))[i]! = mul (modeMass ms n)[i]! ms[i]!.root := by
      simp [modeMass,getElem!_pos,Array.size_mapIdx,lt]
    rw [e,pow_succ,←mul_assoc]; exact I.contains_mul ih rt

def markColumns (ms : Array Mark) (n : ℕ) := sumColumns ms.size 1025
  (fun i j => mul (modeMass ms n)[i]! ms[i]!.cosines[j]!)

private theorem indexed_average (a : RealAtoms) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.range a.length,a[i]!.2*f a[i]!.1 = atomAverage a f := by
  induction a with
  | nil => simp [atomAverage]
  | cons x a ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simpa [atomAverage,add_comm] using congrArg (fun z => z+x.2*f x.1) ih

/-- The actual 1025 accumulated columns enclose the real Fourier transform of
the iid warning product, at each frequency and every mode. -/
theorem printed_columns (r : Trial) (hr : r ∈ trials) (hk : 1<r.k) (n j : ℕ) (hj : j≤1024) :
    (markColumns (makeMarks (trialProducts r (r.k-1))) n)[j]!.Contains
    (∫ p,mark (node n ((j:ℝ)/16)) p ∂(productLaw (r.k-1) (by omega) (TrialLaw.law r (TrialLaw.valid_printed r hr)):Measure Message)).re := by
  let l := trialProducts r (r.k-1)
  let a := exactProducts (exactAtoms r) (r.k-1)
  let ms := makeMarks l
  have rep : Represents l a := products_represent (atoms_represent r (TrialLaw.valid_printed r hr)) _
  obtain ⟨len,items⟩ := List.forall₂_iff_get.mp rep
  have size : ms.size=l.length := by simp [ms,mark_array]
  have guards := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp printed_trial_guards r hr)).1
  have bounds (i : ℕ) (hi : i< ms.size) (j : ℕ) (hj : j<1025) :
      (mul (modeMass ms n)[i]! ms[i]!.cosines[j]!).Contains (a[i]!.2*markValue n j a[i]!.1) := by
    have il : i<l.length := by omega
    have ia : i<a.length := by omega
    have incl := items i il ia
    change l[i].1.Contains a[i].1 ∧ l[i].2.Contains a[i].2 at incl
    have guard := List.all_eq_true.mp guards l[i] (List.getElem_mem il)
    have me : ms[i]! = atomMark l[i] := by simp [ms,mark_array,getElem!_pos,il]
    obtain ⟨wt,rt,c⟩ := mark_at_atom incl.1 incl.2 guard
    rw [←me] at wt rt c
    have term := I.contains_mul (mass_at ms i hi _ _ wt rt n) (c j (by omega))
    simpa [markValue,getElem!_pos,ia,mul_assoc] using term
  have sum := (sum_columns_contains ms.size 1025 _ _ bounds).2 j (by omega)
  change (markColumns ms n)[j]!.Contains (∑ i ∈ Finset.range ms.size,a[i]!.2*markValue n j a[i]!.1) at sum
  rw [size,len,indexed_average] at sum
  rw [finite_mark_average]; exact sum

end SPA
