module
public import SPAnalysis.OrbitHead
import all SPAnalysis.OrbitHead
public import SPAnalysis.OrbitMeshSum
import all SPAnalysis.OrbitMeshSum
public import SPAnalysis.OrbitDamping
import all SPAnalysis.OrbitDamping
@[expose] public section


noncomputable section
open SurveyPropagation SurveyPropagation.Fourier Finset
namespace SPA.Global.Reference
open Grid ThreeBox
set_option maxRecDepth 8000

abbrev dampRows {m d b out} (tr : ImageTrace m d b out) := dampingArray m tr.v tr.X tr.curve tr.head tr.rest

theorem damp_rows {k : ℕ} (hk : k=3 ∨ k=4) (p : Fin (panelCount k)) {t : ℝ}
    (ht : t∈panelRegion k p) {d : Domain} (D : DomainFacts k p d) {b out : Box} {m : OrbitMatrices}
    (tr : ImageTrace m d b out) (chk : CheckedMatrices m) {x : SurveyPropagation.Law}
    (mx : MomentBox b x) (fin : finiteInverse x) (cap : inverseMoment x≤(groupCap k:ℝ))
    (i : ℕ) (hi : i<1235) :
    let w := productLaw (k-1) (by omega) x
    let z := dampAt (countRate k t.toNNReal) w i
    let f := (dampRows tr)[i]!
    z≤value f.top ∧ |z-(value f.center+value f.linear*value tr.v.q*headField tr.v w i+
      (t*k-value tr.v.q)*value f.density)|≤value f.error := by
  let w := productLaw (k-1) (by omega) x
  let v := tr.v
  let c := centerField v i
  let h := headField v w i
  let o := nodeField w i-c-h
  let u := t*k-value v.q
  have q := rate_coordinate hk p D tr.input ht
  obtain ⟨H,R⟩ := head_rest (show 2<k by omega) D.same_k tr chk mx i hi
  let T := value v.tail
  have input := (input_mass hk p ht D tr.input mx fin cap).1
  let e := k-3
  have E1 : e+1=k-2 := by dsimp only [e]; omega
  have E2 : e+2=k-1 := by dsimp only [e]; omega
  have tail := projected_field (e:=e) x fin i hi m chk T (by simpa only [E1] using input)
  dsimp only at tail
  simp only [E2] at tail
  let P := ∑ j ∈ range 64,basisMatrix j i*sparse w j
  let K := ∑ j ∈ range 64,curveMatrix j i*sparse w j
  have curve_upper : K≤value tr.curve[i]!.hi := by
    apply le_trans _ (((chk.C _ _ tr.cmap).2.2 i hi).2)
    apply sum_le_sum; intro j hj
    exact mul_le_mul_of_nonneg_left (disp_bounds (show 2<k by omega) D.same_k tr.input mx j (mem_range.mp hj)).2 (curvature_nonneg j i)
  have center := (chk.A _ _ tr.xmap).2.2 i hi
  have hO : |o|≤value (max 0 (tr.curve[i]!.hi+tr.rest[i]!.hi+upProduct m.tail[i]! v.tail)) := by
    rw [value_max,value_add,value_add]
    apply le_trans _ (le_max_right _ _)
    have eo : o=(nodeField w i-P)+(P-c-h) := by dsimp only [o]; ring
    rw [eo]; apply (abs_add_le _ _).trans
    change |nodeField w i-P|≤K+value m.tail[i]!*T at tail
    change |P-c-h|≤value tr.rest[i]!.hi at R
    linarith only [tail,curve_upper,R,le_up m.tail[i]! v.tail,show T=value v.tail from rfl]
  have hH : |h|≤value (max 0 tr.head[i]!.hi) := H.trans (by rw [value_max]; exact le_max_right _ _)
  have sumField : c+h+o=nodeField w i := by dsimp only [o]; ring
  have sumRate : value v.q+u=t*k := by dsimp only [u]; ring
  have tpos := density_pos k (by omega) t (domain_of_region hk p ht)
  have neg : (value v.q+u)*(c+h+o)≤0 := by
    rw [sumRate,sumField]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (field_range w i).2
  have row := orbit_damping_sound tr.X[i]! (max 0 tr.head[i]!.hi)
    (max 0 (tr.curve[i]!.hi+tr.rest[i]!.hi+upProduct m.tail[i]! v.tail)) v.q v.dq
    (le_max_left _ _) (le_max_left _ _) q.2.1 q.2.2 (c:=c) (h:=h) (o:=o) (u:=u)
    center hH hO q.1 (sumField ▸ (field_range w i).1) neg
  have eqz : dampAt (countRate k t.toNNReal) w i=Real.exp ((value v.q+u)*(c+h+o)) := by
    rw [sumRate,sumField]; apply congrArg Real.exp
    change 2*(countRate k t.toNNReal:ℝ)*nodeField w i=t*k*nodeField w i
    simp only [countRate,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat,Real.coe_toNNReal _ tpos.le]; ring
  have sz := (chk.A _ _ tr.xmap).2.1
  have xi : i<tr.X.size := sz ▸ hi
  dsimp only
  rw [eqz,getElem!_pos _ i (show i<(dampRows tr).size by simpa [dampRows,dampingArray] using xi)]
  simpa only [dampRows,dampingArray,Array.getElem_ofFn] using row

end SPA.Global.Reference
