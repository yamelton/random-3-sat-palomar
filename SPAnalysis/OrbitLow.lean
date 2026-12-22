module
public import SPAnalysis.OrbitDampRows
import all SPAnalysis.OrbitDampRows
public import SPAnalysis.OrbitLinearSum
import all SPAnalysis.OrbitLinearSum
@[expose] public section


noncomputable section
open SurveyPropagation SurveyPropagation.Fourier Finset
namespace SPA.Global.Reference
open Grid ThreeBox
set_option maxRecDepth 8000

theorem map_value {α : Type} [Inhabited α] (f : α → ℤ) (a : Array α) {j : ℕ} (hj : j<a.size) :
    value ((a.map f)[j]!)=value (f a[j]!) := by
  rw [getElem!_pos _ j (by simpa only [Array.size_map] using hj),getElem!_pos a j hj,Array.getElem_map]

theorem head_budget (jac : Array Grid) (v : InputBox) (r : ℕ) (J δ : ℕ → ℝ) (n : ℕ)
    (jg : ∀ j<n,(jac[r*24+j]!).Contains (J j)) (dd : ∀ j<n,|δ j|≤value v.radii[j]!) :
    (∑ j ∈ range n,|J j| * |δ j|)≤value (headError jac v r n) := by
  induction n with
  | zero => simp [headError]
  | succ n ih =>
    rw [sum_range_succ,headError,value_add]
    apply add_le_add (ih (fun j hj => jg j (by omega)) (fun j hj => dd j (by omega)))
    exact (mul_le_mul (abs_le_grid (jg n (by omega))) (dd n (by omega)) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_le_grid (jg n (by omega))))).trans (le_up _ _)

theorem low_rows {k : ℕ} (hk : k=3 ∨ k=4) (p : Fin (panelCount k)) {t : ℝ}
    (ht : t∈panelRegion k p) {d : Domain} (D : DomainFacts k p d) {b out : Box} {m : OrbitMatrices}
    (tr : ImageTrace m d b out) (chk : CheckedMatrices m) {x : SurveyPropagation.Law}
    (mx : MomentBox b x) (fin : finiteInverse x) (cap : inverseMoment x≤(groupCap k:ℝ))
    (r : ℕ) (hr : r<64) :
    let w := productLaw (k-1) (by omega) x
    let damp := dampRows tr
    let low := ∑ i ∈ range 1235,weightMatrix i r*dampAt (countRate k t.toNNReal) w i
    let center := ∑ i ∈ range 1235,weightMatrix i r*value damp[i]!.center
    (tr.y[r]!).Contains center ∧ |low-center|≤value (tr.errors[r]!.hi+upProduct tr.v.q (headError tr.jac tr.v r 24)+
      upProduct tr.v.dq (grAbs tr.density[r]!)) := by
  let w := productLaw (k-1) (by omega) x
  let v := tr.v
  let a := dampRows tr
  let W (i : ℕ) := weightMatrix i r
  let z (i : ℕ) := dampAt (countRate k t.toNNReal) w i
  let J (j : ℕ) := ∑ i ∈ range 1235,W i*basisMatrix j i*value a[i]!.linear
  let δ := displacement v w
  have sz : a.size=1235 := by simpa only [a,dampRows,dampingArray,Array.size_ofFn] using (chk.A _ _ tr.xmap).2.1
  have access (f : DampingInput → ℤ) (i : ℕ) (hi : i∈range 1235) :
      value ((a.map f)[i]!)=value (f a[i]!) := map_value f a (sz ▸ mem_range.mp hi)
  have summ (g : ℕ → ℝ) (f : DampingInput → ℤ) :
      (∑ i ∈ range 1235,g i*value ((a.map f)[i]!))=∑ i ∈ range 1235,g i*value (f a[i]!) := by
    apply sum_congr rfl; intro i hi; rw [access f i hi]
  have center := (chk.W _ _ tr.ymap).2.2 r hr
  have den := (chk.W _ _ tr.dmap).2.2 r hr
  have err := ((chk.absW _ _ tr.emap).2.2 r hr).2
  rw [summ] at center den err
  have jb (j : ℕ) (hj : j<24) : (tr.jac[r*24+j]!).Contains (J j) := by
    have m := (chk.J _ _ tr.jmap).2.2 (r*24+j) (by omega)
    rw [summ] at m
    simpa only [show (r*24+j)/24=r by omega,show (r*24+j)%24=j by omega,J,W] using m
  have hb := head_budget tr.jac v r J δ 24 jb (fun j hj => (disp_bounds (show 2<k by omega) D.same_k tr.input mx j (by omega)).1)
  have qr := rate_coordinate hk p D tr.input ht
  have total := linear_sum_budget (m:=1235) (n:=24) W z (fun i => value a[i]!.center) (fun i => value a[i]!.linear)
    (fun i => value a[i]!.density) (fun i => value a[i]!.error) basisMatrix δ (value v.q) (t*k-value v.q)
    (value_nonneg qr.2.1) (fun i hi => (damp_rows hk p ht D tr chk mx fin cap i hi).2)
  dsimp only
  refine ⟨center,total.trans ?_⟩
  simp only [value_add]
  apply add_le_add (add_le_add err ((mul_le_mul_of_nonneg_left hb (value_nonneg qr.2.1)).trans (le_up _ _)))
  exact (mul_le_mul qr.1 (abs_le_grid den) (abs_nonneg _) (value_nonneg qr.2.2)).trans (le_up _ _)

end SPA.Global.Reference
