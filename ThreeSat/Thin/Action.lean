module
public import ThreeSat.Thin.Norm
import all ThreeSat.Thin.Norm
@[expose] public section


/-! Separating the calibrated part of the row operator from the
error due to the failure of complete revelation. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree
variable {P : Process} {E : Experiment}

def entry (P : Process) (l k : ℕ) := ∫ a : Factor, a.val * B a.val l k ∂P.data.μ
def action (P : Process) (L : ℕ) (u : Vec) (l : ℕ) :=
  ∑ k ∈ range L, entry P l k * u k

theorem entry_mean (P : Process) (l k : ℕ) :
    Mean P.data.μ (fun a => a.val * B a.val l k) (entry P l k) := by
  apply Mean.of_int
  apply bounded' (by unfold B; fun_prop)
  intro a
  exact ⟨mul_nonneg a.2.1.le (B_nn (Ioc_subset_Icc_self a.2) _ _),
    mul_le_one₀ a.2.2 (B_nn (Ioc_subset_Icc_self a.2) _ _)
      (B_bound (Ioc_subset_Icc_self a.2) _ _)⟩

theorem entry_nn (P : Process) (l k : ℕ) : 0 ≤ entry P l k :=
  (entry_mean P l k).nonneg (fun a => mul_nonneg a.2.1.le (B_nn (Ioc_subset_Icc_self a.2) _ _))

theorem action_nn {L : ℕ} {u : Vec} (hu : ∀ i < L, 0 ≤ u i) (l : ℕ) :
    0 ≤ action P L u l :=
  sum_nonneg fun k hk => mul_nonneg (entry_nn _ _ _) (hu k (mem_range.mp hk))

def liftPre (p : Point) : Factor := ⟨pre p,pre_ok p⟩
@[fun_prop] theorem liftPre_m : Measurable liftPre := by
  unfold liftPre; apply Measurable.subtype_mk; fun_prop

theorem law_pre (hp : E.prior = P.data.μ.map lack) : E.law.map liftPre = P.data.μ := by
  let f (z : Msg) : Factor := ⟨1-z.val,sub_pos.mpr z.2.2,sub_le_self _ z.2.1⟩
  have hm : Measurable f := by unfold f; apply Measurable.subtype_mk; fun_prop
  have he : f ∘ lack = id := by
    funext a
    ext
    simp [f,lack]
  change E.law.map (f ∘ Prod.fst) = _
  rw [← Measure.map_map hm measurable_fst,← Experiment.prior,hp,Measure.map_map hm lack_meas,
    he,Measure.map_id]

theorem post_mean (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack) (l k : ℕ) :
    Mean E.law (fun p => post p * B (pre p) l k) (entry P l k) := by
  have hh (j : ℕ) : Mean E.law (fun p => (X p-x p)*(1-x p)^k*x p^j) 0 := by
    have hu := Experiment.orthogonal_row (E := E) (f := fun p => (X p-x p)*x p^j)
      (g := x) (fun n => (Experiment.orthogonal h (j+n)).congr (fun p => by
        rw [pow_add,mul_assoc])) k
    exact hu.congr fun p => by ring
  have hm := mean_pull liftPre_m (law_pre hp) (entry_mean P l k)
  refine (hm.sub ((hh (l-k)).scale (l.choose k))).congr ?_ (by ring)
  intro p
  simp only [liftPre,post,pre,B,sub_sub_cancel]
  ring

def form (L : ℕ) (u v : Vec) (p : Point) :=
  ∑ l ∈ range L, u l * ∑ k ∈ range L, B (pre p) l k * v k

theorem form_mean (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack) (L : ℕ) (u v : Vec) :
    Mean E.law (fun p => post p * form L u v p)
      (∑ l ∈ range L, u l * action P L v l) := by
  refine (Mean.finite_sum (range L) fun l _ =>
    (Mean.finite_sum (range L) fun k _ => (post_mean h hp l k).mul (v k)).scale (u l)).congr ?_
  intro p
  simp only [form,mul_sum,mul_left_comm,mul_comm]

def inverse (P : Process) := ∫ a : Factor, a.val⁻¹ ∂P.data.μ

theorem pre_inverse (hp : E.prior = P.data.μ.map lack) : Mean E.law xGap (inverse P) := by
  refine ⟨E.finite,?_⟩
  rw [inverse,← law_pre hp,integral_map liftPre_m.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  rfl

theorem error_point {c : ℝ} (hc : 0 < c) (p : Point) :
    (√(post p)-post p) * √(pre p)⁻¹ ≤
      c * (X p * (1-X p)) + xGap p / (4*c) := by
  have hz := (post_ok p).1
  have he : (√(post p)-post p)^2 ≤ X p * (1-X p) := by
    have hh : post p ≤ √(post p) := Real.le_sqrt_of_sq_le
      (by rw [sq]; exact mul_le_of_le_one_right hz (post_ok p).2)
    have hu := mul_le_mul_of_nonneg_left hh hz
    rw [show X p * (1-X p) = (1-post p)*post p by unfold post; ring]
    nlinarith only [hu,Real.sq_sqrt hz]
  have hw := Real.sq_sqrt (inv_nonneg.mpr (pre_ok p).1.le)
  change _ ≤ _ + (pre p)⁻¹ / (4*c)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2*c*(√(post p)-post p)-√(pre p)⁻¹),
    mul_le_mul_of_nonneg_left he (sq_nonneg c),hw]

end ThreeSat.Thin
