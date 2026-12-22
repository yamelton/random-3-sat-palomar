module
public import SPAnalysis.OrbitMatrixTests
import all SPAnalysis.OrbitMatrixTests
public import SPAnalysis.OrbitMatrixSemantics
import all SPAnalysis.OrbitMatrixSemantics
public import SPAnalysis.OrbitWeights
import all SPAnalysis.OrbitWeights
@[expose] public section


noncomputable section
open Finset
namespace SPA.Global.Reference
open Grid ThreeBox
set_option maxRecDepth 8000

private theorem upper_mono {a b : I} (h : a.hi≤b.hi) : a.upper≤b.upper :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) I.unit_pos.le

def acts (m : PackedMap) (rows cols : ℕ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ x out,mapPoints m x=some out → x.size=cols ∧ out.size=rows ∧
    ∀ i < rows,(out[i]!).Contains (∑ j ∈ range cols,A j i*value x[j]!)

private theorem acts_of_test {m : PackedMap} {nr nc : ℕ} {f : ℕ → ℕ → I} {A : ℕ → ℕ → ℝ}
    (test : mapTest m nr nc f=true) (sem : ∀ j < nc,∀ i < nr,(f j i).Contains (A j i)) : acts m nr nc A := by
  intro x o run
  obtain ⟨rows,cols,fit,rep⟩ := reference_map test sem
  have len : x.size=m.packed.size := by by_contra h; simp [mapPoints,h] at run
  have q := PackedMap.point_map fit rep run
  exact ⟨len.trans cols,q.1.trans rows,fun i hi => by rw [←cols,←len]; exact q.2 i (rows ▸ hi)⟩

private theorem tested {M : OrbitMatrices} (built : orbitMatrices=some M) (j : ℕ) (hj : j < 7) :
    audit M j=true := by simpa only [certified,built] using all_matrices_checked ⟨j,hj⟩

structure CheckedMatrices (m : OrbitMatrices) : Prop where
  A : acts m.coeff 1235 64 basisMatrix
  absA : acts m.absCoeff 1235 64 (fun j i => |basisMatrix j i|)
  C : acts m.curvature 1235 64 curveMatrix
  W : acts m.weights 64 1235 weightMatrix
  absW : acts m.absWeights 64 1235 (fun j r => |weightMatrix j r|)
  J : acts m.products 1536 1235 (fun j i => weightMatrix j (i/24)*basisMatrix (i%24) j)
  tail : ∀ i < 1235, ‖SurveyPropagation.Fourier.coefficient
    (SurveyPropagation.Fourier.node (i/65) (((i%65:ℕ):ℝ)/8)) 256‖≤value m.tail[i]!
  remainder : ∀ r < 64,(add (scale aliasFactor (20*(orders[r]!+14))) (rat 1 (10^13))).upper≤value m.remainder[r]!
  high : ∀ n < 19,∀ r < 64,∀ s : ℕ → ℝ,(∀ j,0≤ s j) → (∀ j,s j≤1) →
    (toGrid ((m.high[n]!)[r]!)).Contains (∑ j ∈ range 448,actualW n (j+65) r*s j)

theorem checked_matrices {m : OrbitMatrices} (built : orbitMatrices=some m) : CheckedMatrices m := by
  have all := tested built 6 (by decide)
  change otherTest m=true at all
  simp only [otherTest,Bool.and_eq_true,decide_eq_true_eq] at all
  obtain ⟨⟨⟨_,tail⟩,high⟩,rem⟩ := all
  refine ⟨acts_of_test (tested built 0 (by decide)) (fun j hj i hi => (linear_entries j i hj hi).1),
    acts_of_test (tested built 1 (by decide)) (fun j hj i hi => I.contains_absI (linear_entries j i hj hi).1),
    acts_of_test (tested built 2 (by decide)) (fun j hj i hi => (linear_entries j i hj hi).2),
    acts_of_test (tested built 3 (by decide)) (fun j hj r hr => weight_entries j r hj hr),
    acts_of_test (tested built 4 (by decide)) (fun j hj r hr => I.contains_absI (weight_entries j r hj hr)),
    acts_of_test (tested built 5 (by decide)) (fun j hj i hi => I.contains_mul (weight_entries j (i/24) hj (by omega))
      (linear_entries (i%24) j (by omega) hj).1),?_,?_,?_⟩
  · intro i hi
    have top := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp tail i (List.mem_range.mpr hi))).2
    have idx {X : Type} [Inhabited X] {N : ℕ} (f : Fin N → X) (i : ℕ) (hi : i < N) :
        (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by rw [getElem!_pos (Array.ofFn f) i (by simpa using hi),Array.getElem_ofFn]
    have a := (coeff_row (i/65) (i%65) 256).2 256 le_rfl
    have aa := I.contains_add (I.contains_absI a.1) (I.contains_absI a.2)
    have v := of_decide_eq_true top
    simp only [nodes,idx _ _ hi,node] at v
    have low := (Complex.norm_le_abs_re_add_abs_im _).trans aa.2
    have ub := upper_mono v
    have point : (toFine (grPoint m.tail[i]!)).Contains (value m.tail[i]!) := fine_contains ⟨le_rfl,le_rfl⟩
    have exactVal : (toFine (grPoint m.tail[i]!)).upper=value m.tail[i]! := by
      apply le_antisymm _ point.2; exact point.1
    exact low.trans (ub.trans_eq exactVal)
  · intro r hr
    have v := of_decide_eq_true (List.all_eq_true.mp rem r (List.mem_range.mpr hr))
    have b := upper_mono v
    have pt : (toFine (grPoint m.remainder[r]!)).Contains (value m.remainder[r]!) := fine_contains ⟨le_rfl,le_rfl⟩
    exact b.trans pt.1
  · intro n hn r hr s s0 s1
    have q := List.all_eq_true.mp (List.all_eq_true.mp high _ (List.mem_range.mpr hn)) r (List.mem_range.mpr hr)
    simp only [fineInside,Bool.and_eq_true,decide_eq_true_eq] at q
    have tr := high_band n r hr s s0 s1
    apply fine_iff.mp
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast q.2.1) I.unit_pos.le).trans tr.1,
      tr.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast q.2.2) I.unit_pos.le)⟩

end SPA.Global.Reference
