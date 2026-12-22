module
public import SPAnalysis.OrbitLow
import all SPAnalysis.OrbitLow
public import SPAnalysis.OrbitMeshTail
import all SPAnalysis.OrbitMeshTail
public import SPAnalysis.OrbitImageTrace
import all SPAnalysis.OrbitImageTrace
public import SPAnalysis.OrbitToTheorem
import all SPAnalysis.OrbitToTheorem
@[expose] public section


noncomputable section
open SurveyPropagation SurveyPropagation.Fourier Finset MeasureTheory
namespace SPA.Global.Reference
open Grid ThreeBox
set_option maxRecDepth 8000

theorem high_sum (m : OrbitMatrices) (chk : CheckedMatrices m) (ρ : NNReal) (w : SurveyPropagation.Law)
    (a : Array DampingInput) (r : ℕ) (hr : r<64) (N : ℕ) (hN : N≤19)
    (top : ∀ n<N,damping ρ w n 0≤value a[n*65]!.top) :
    (highError m a r N).Contains (∑ n ∈ range N,highValue ρ w n r) := by
  induction N with
  | zero => simp [highError,Grid.Contains]
  | succ n ih =>
    have h := ih (by omega) (fun j hj => top j (by omega))
    have b := high_cell_bound m chk ρ w n r (by omega) hr (top n (by omega))
    change value (highError m a r n).lo≤_ ∧ _≤value (highError m a r n).hi at h
    change value (_+_)≤_ ∧ _≤value (_+_)
    rw [sum_range_succ,value_add,value_add]
    exact ⟨add_le_add h.1 b.1,add_le_add h.2 b.2⟩

private theorem shift7 (x : ℤ) : value x/128≤value (ceilShift x 7) := by
  have h := div_le_div_of_nonneg_right (ceil_bound x 7) grid_pos.le
  unfold value; convert h using 1 <;> ring

private theorem grid_half : value (gridOne/2)=1/2 := by
  have hh : (gridOne/2 : ℤ)+(gridOne/2)=gridOne := by decide
  have real := congrArg value hh
  rw [value_add,value_one] at real; linarith

theorem output_coordinate {k : ℕ} (hk : k=3 ∨ k=4) (p : Fin (panelCount k)) {t : ℝ}
    (ht : t∈panelRegion k p) {d : Domain} (D : DomainFacts k p d) {b out : Box} {m : OrbitMatrices}
    (tr : ImageTrace m d b out) (chk : CheckedMatrices m) {x : SurveyPropagation.Law}
    (mx : MomentBox b x) (fin : finiteInverse x) (cap : inverseMoment x≤(groupCap k:ℝ))
    (r : ℕ) (hr : r<64) : (out[r]!).Contains (SurveyPropagation.moment (update k (by omega) t.toNNReal x) (orders[r]!)) := by
  let w := productLaw (k-1) (by omega) x
  let ρ := countRate k t.toNNReal
  let a := dampRows tr
  let v := tr.v
  let y := update k (by omega) t.toNNReal x
  let h := orders[r]!
  let L := ∑ i ∈ range 1235,weightMatrix i r*dampAt ρ w i
  let C := ∑ i ∈ range 1235,weightMatrix i r*value a[i]!.center
  let H := ∑ n ∈ range 19,highValue ρ w n r
  have capD (n : ℕ) (hn : n<19) : damping ρ w n 0≤value a[n*65]!.top := by
    have h' := (damp_rows hk p ht D tr chk mx fin cap (n*65) (by omega)).1
    simpa only [dampAt,Nat.mul_div_cancel _ (by decide : 0<65),Nat.mul_mod_left,Nat.cast_zero,zero_div] using h'
  have high := high_sum m chk ρ w a r hr 19 le_rfl capD
  obtain ⟨center,low⟩ := low_rows hk p ht D tr chk mx fin cap r hr
  let e := tr.errors[r]!.hi+upProduct v.q (headError tr.jac v r 24)+upProduct v.dq (grAbs tr.density[r]!)
  change |L-C|≤value e at low
  change value tr.y[r]!.lo≤C ∧ C≤value tr.y[r]!.hi at center
  change value (highError m a r 19).lo≤H ∧ H≤value (highError m a r 19).hi at high
  have rng := order_range ⟨r,hr⟩
  have idh : h-1+1=h := Nat.sub_add_cancel rng.1
  have hw := finiteInverse_productLaw (k-1) (by omega) x fin
  have field := (input_mass hk p ht D tr.input mx fin cap).2.1
  have ex := orbit_moment_error k (by omega) t.toNNReal x (h-1) (by have lim : h≤256 := rng.2; omega)
    hw (by rw [field_mass_eq k (by omega) x fin]; exact field)
  dsimp only at ex
  rw [idh,mesh_decomposition ρ w r hr] at ex
  have rem := chk.remainder r hr
  let Z := SurveyPropagation.moment y h
  have eb : |Z-(1/2+(L+H))|≤value (ceilShift a[18*65]!.top 7)+value m.remainder[r]! :=
    ex.trans (add_le_add ((div_le_div_of_nonneg_right (capD 18 (by decide)) (by norm_num : (0:ℝ)≤128)).trans (shift7 _)) rem)
  obtain ⟨lo,hi⟩ := abs_le.mp low
  obtain ⟨zl,zu⟩ := abs_le.mp eb
  have z0 : 0≤Z := moment_nonneg _ _
  have z1 : Z≤1 := by simpa [Z,SurveyPropagation.moment] using moment_antitone y (Nat.zero_le h)
  rw [tr.at_coord r hr]
  apply fine_contains
  change value (max 0 (gridOne/2+tr.y[r]!.lo-(e+ceilShift a[18*65]!.top 7+m.remainder[r]!)+(highError m a r 19).lo))≤Z ∧
    Z≤value (min gridOne (gridOne/2+tr.y[r]!.hi+(e+ceilShift a[18*65]!.top 7+m.remainder[r]!)+(highError m a r 19).hi))
  simp only [value_max,value_min,value_zero,value_one,value_add,value_sub,max_le_iff,le_min_iff]
  have half' : value (gridOne/((2:ℕ):ℤ))=(1/2:ℝ) := grid_half
  exact ⟨⟨z0,by linarith only [grid_half,half',zl,lo,high.1,center.1]⟩,⟨z1,by linarith only [grid_half,half',zu,hi,high.2,center.2]⟩⟩

theorem real_orbit_image : RealOrbitImage := by
  intro k hk p d D m built t ht b out iv run x mx fin cap
  obtain ⟨tr⟩ := image_trace run
  exact ⟨tr.length,output_coordinate hk p ht D tr (checked_matrices built) mx fin cap⟩

end SPA.Global.Reference
