module
public import SPAnalysis.OrbitImageData
import all SPAnalysis.OrbitImageData
public import SPAnalysis.OrbitNode
import all SPAnalysis.OrbitNode
@[expose] public section


noncomputable section
open SurveyPropagation Finset
namespace SPA.Global.Reference
open Grid ThreeBox
set_option maxRecDepth 8000

def displacement (v : InputBox) (w : SurveyPropagation.Law) (r : ℕ) := sparse w r-value v.center[r]!
def headField (v : InputBox) (w : SurveyPropagation.Law) (i : ℕ) :=
  ∑ j ∈ range 24,basisMatrix j i*displacement v w j
def centerField (v : InputBox) (i : ℕ) := ∑ j ∈ range 64,basisMatrix j i*value v.center[j]!

theorem curvature_nonneg (r i : ℕ) : 0≤curveMatrix r i := by
  apply sum_nonneg; intro j hj
  dsimp only [curve]; split
  · rename_i c
    have q := (segment_data j (mem_range.mp hj)).2.2.2
    rw [if_neg c.1] at q
    apply mul_nonneg (abs_nonneg _)
    apply Rat.cast_nonneg.mpr
    unfold curvatureRatio
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast q.2.1.le))
      (sub_nonneg.mpr (by exact_mod_cast q.2.2.1.le))) (mul_nonneg (by norm_num) (sq_nonneg _))
  · exact le_rfl

theorem part_at {b : Box} {d : Domain} {v : InputBox} (tr : InputTrace b d v) (low : Bool) (j : ℕ) (hj : j<64) :
    value ((radiiPart v low)[j]!)=if (decide (j<24))=low then value v.radii[j]! else 0 := by
  have sz : v.radii.size=64 := by simp only [tr.radii,inputPowers,Array.size_map,tr.length]
  have ps : (radiiPart v low).size=64 := by simp [radiiPart,sz]
  rw [getElem!_pos _ j (ps ▸ hj),getElem!_pos v.radii j (sz ▸ hj)]
  cases low <;> by_cases h : j<24 <;> simp [radiiPart,h]

theorem disp_bounds {k : ℕ} (hk : 2<k) {d : Domain} (dk : d.k=k) {b : Box} {v : InputBox}
    (tr : InputTrace b d v) {x : SurveyPropagation.Law} (mx : MomentBox b x) (j : ℕ) (hj : j<64) :
    let w := productLaw (k-1) (by omega) x
    |displacement v w j| ≤value v.radii[j]! ∧ sparse w j≤value v.top[j]! := by
  have h := input_coordinate tr mx j hj
  dsimp only at h ⊢
  simpa only [displacement,sparse,productLaw_moment,dk] using And.intro h.1 h.2.1

private theorem sum_parts (f : ℕ → ℝ) : (∑ j ∈ range 64,f j)=(∑ j ∈ range 24,f j)+(∑ j ∈ range 40,f (24+j)) :=
  sum_range_add (f:=f) 24 40

theorem head_rest {k : ℕ} (hk : 2<k) {d : Domain} (dk : d.k=k) {b out : Box} {m : OrbitMatrices}
    (tr : ImageTrace m d b out) (chk : CheckedMatrices m) {x : SurveyPropagation.Law} (mx : MomentBox b x)
    (i : ℕ) (hi : i<1235) :
    let w := productLaw (k-1) (by omega) x
    |headField tr.v w i|≤value tr.head[i]!.hi ∧
    |(∑ j ∈ range 64,basisMatrix j i*sparse w j)-centerField tr.v i-headField tr.v w i|≤value tr.rest[i]!.hi := by
  let w := productLaw (k-1) (by omega) x
  let v := tr.v
  let f (j : ℕ) := basisMatrix j i*displacement v w j
  let g (j : ℕ) := |basisMatrix j i| *value v.radii[j]!
  have pt (j : ℕ) (hj : j<64) : |f j|≤g j := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (disp_bounds hk dk tr.input mx j hj).1 (abs_nonneg _)
  have mapVal (low : Bool) : (∑ j ∈ range 64,|basisMatrix j i| *value ((radiiPart v low)[j]!))=
      if low then ∑ j ∈ range 24,g j else ∑ j ∈ range 40,g (24+j) := by
    rw [sum_parts]
    have a (j : ℕ) (hj : j∈range 24) := part_at tr.input low j (show j<64 by have := mem_range.mp hj; omega)
    have c (j : ℕ) (hj : j∈range 40) := part_at tr.input low (24+j) (show 24+j<64 by have := mem_range.mp hj; omega)
    cases low <;> simp only [Bool.false_eq_true,if_false,if_true]
    · have l : (∑ j ∈ range 24,|basisMatrix j i| *value ((radiiPart v false)[j]!))=0 := by
        apply sum_eq_zero; intro j hj; rw [a j hj]; simp [mem_range.mp hj]
      rw [l,zero_add]; apply sum_congr rfl; intro j hj; rw [c j hj]; simp [g,v]
    · have u : (∑ j ∈ range 40,|basisMatrix (24+j) i| *value ((radiiPart v true)[24+j]!))=0 := by
        apply sum_eq_zero; intro j hj; rw [c j hj]; simp
      rw [u,add_zero]; apply sum_congr rfl; intro j hj; rw [a j hj]; simp [g,v,mem_range.mp hj]
  have H := ((chk.absA _ _ tr.hmap).2.2 i hi).2
  have R := ((chk.absA _ _ tr.rmap).2.2 i hi).2
  rw [mapVal true] at H; rw [mapVal false] at R
  have eqn : (∑ j ∈ range 64,basisMatrix j i*sparse w j)-centerField v i=(∑ j ∈ range 64,f j) := by
    dsimp only [centerField,f,displacement]; simp only [mul_sub,sum_sub_distrib]
  dsimp only; change _ ∧ |_-centerField v i-headField v w i|≤_
  constructor
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j hj => pt j (by have := mem_range.mp hj; omega))).trans H)
  · rw [eqn,sum_parts,show headField v w i=∑ j ∈ range 24,f j from rfl,add_sub_cancel_left]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j hj => pt (24+j) (by have := mem_range.mp hj; omega))).trans R)

end SPA.Global.Reference
