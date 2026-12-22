module
public import ThreeSat.Binomial.Columns
import all ThreeSat.Binomial.Columns
@[expose] public section


/-! Projections of the two-variable real transform. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

def col (m : Index) (z : Node) := front m.1 z.1 * rear m.2 z.2
def unitCol (m : Index) (z : Node) := (col m z).re

theorem col_meas (m : Index) : Measurable (col m) :=
  ((coeff_m _).comp (measurable_subtype_coe.comp measurable_fst)).mul
    ((coeff_m _).comp (measurable_subtype_coe.comp measurable_snd))

theorem test_prod (F : Frame) (a c : Front → ℂ) (b d : Rear → ℂ) :
    test F.law (fun z => a z.1*b z.2) (fun z => c z.1*d z.2) =
      test F.σ a c * test F.τ b d := by
  simp only [test,mul_mul_mul_comm (a _)]
  exact integral_prod_mul (fun s => a s*c s) (fun t => b t*d t)

theorem col_gram (F : Frame) (m n : Index) :
    test F.law (col m) (fun z => conj (col n z)) =
      if m=n then (Info.weight n.1:ℂ) else 0 := by
  simp only [col,map_mul]
  erw [test_prod F (front m.1) (fun z => conj (front n.1 z)) (rear m.2)
    (fun z => conj (rear n.2 z)),front_gram,rear_gram]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

theorem col_null (F : Frame) (m n : Index) : test F.law (col m) (col n) = 0 := by
  erw [test_prod F (front m.1) (front n.1) (rear m.2) (rear n.2),front_cancel,zero_mul]

theorem col_good (F : Frame) (m : Index) : Good F.law (col m) := by
  have hh := (top_rep F m.1).left.int.mul_prod (bottom_rep F m.2).left.int
  refine ⟨col_meas m,?_⟩
  simp only [col,norm_mul,mul_pow]
  exact hh

theorem real_gram {S : Type} [MeasurableSpace S] {μ : Measure S} {f g : S → ℂ} {a : ℝ}
    (h : Good μ f) (j : Good μ g)
    (he : test μ f (fun z => conj (g z)) = (a:ℂ)) (hn : test μ f g = 0) :
    Mean μ (fun z => 2*(f z).re*(g z).re) a := by
  have hi := h.prod j.conjugate
  have hj := h.prod j
  have ha : Mean μ (fun z => (f z * conj (g z)).re) a :=
    ⟨hi.re,(integral_re hi).trans (congrArg Complex.re he)⟩
  have hb : Mean μ (fun z => (f z * g z).re) 0 :=
    ⟨hj.re,(integral_re hj).trans (congrArg Complex.re hn)⟩
  exact (ha.add hb).congr (fun z => scalar_cross _ _) (add_zero _)

theorem units (F : Frame) (m n : Index) :
    Mean F.law (fun z => 2*unitCol m z*unitCol n z)
      (if m=n then Info.weight n.1 else 0) :=
  real_gram (col_good F m) (col_good F n) (by rw [col_gram]; split <;> simp) (col_null F m n)

theorem small_col (F : Frame) (m : Index) : Small F.law (fun z _ => col m z) := by
  refine ⟨(col_meas m).comp measurable_fst,fun p => ⟨(col_good F m).int,?_⟩⟩
  have he := col_gram F m m
  rw [self_test,if_pos rfl,Complex.ofReal_inj] at he
  rw [show (∫ z, ‖col m z‖^2 ∂F.law) = _ from he,xGap]
  apply le_trans (b := 1)
  · rw [← root_sq]; exact root_le _
  exact one_le_inv₀ (xp _) |>.mpr (sub_le_self 1 (xr _).1)

theorem col_hit (F : Frame) (p : Point) (m : Index) :
    test F.law (fun z => signal z.1 z.2 p) (fun z => conj (col m z)) =
      ((Info.weight m.1 * ((X p)^(m.1+2)-X p) * (x p)^m.2:ℝ):ℂ) := by
  simp only [Mellin.signal,col,map_mul]
  erw [test_prod F (fun s => atom s (post p)) (fun s => conj (front m.1 s))
    (fun t : Rear => wave t.val (pre p)) (fun t => conj (rear m.2 t))]
  simp only [post,pre,front_read F (Xr p),rear_read F (xr p),Complex.ofReal_mul]

theorem col_vanish (F : Frame) (p : Point) (m : Index) :
    test F.law (fun z => signal z.1 z.2 p) (col m) = 0 := by
  erw [test_prod F (fun s => atom s (post p)) (front m.1)
    (fun t : Rear => wave t.val (pre p)) (rear m.2)]
  simp only [post,front_null F (Xr p),zero_mul]

theorem osc_hit (F : Frame) (E : Experiment) (m : Index) :
    test F.law (fun z => osc E z.1 z.2) (fun z => conj (col m z)) =
      ((Info.weight m.1 * (E.c (m.1+2) m.2 - E.c 1 m.2):ℝ):ℂ) := by
  have he := (exchange E E F.small (small_col F m).conjugate).2
  have hv := col_hit F
  simp only [test,osc_eq] at hv ⊢
  simp [hv] at he
  refine he.trans ?_
  have hw := ((E.c_mean (m.1+2) m.2).sub (E.c_mean 1 m.2)).scale (Info.weight m.1)
  rw [← (hw.fst E.law).eq,← integral_complex_ofReal]
  apply integral_congr_ae; filter_upwards with u
  simp [Info.mixed]; ring

theorem osc_null (F : Frame) (E : Experiment) (m : Index) :
    test F.law (fun z => osc E z.1 z.2) (col m) = 0 := by
  have he := (exchange E E F.small (small_col F m)).2
  have hv := col_vanish F
  simp only [test,osc_eq] at hv ⊢
  simp [hv] at he
  exact he

theorem projection (F : Frame) (E : Experiment) (m : Index) :
    Mean F.law (fun z => 2*linear E z*unitCol m z)
      (Info.weight m.1 * (E.c (m.1+2) m.2 - E.c 1 m.2)) :=
  real_gram ⟨osc_m E,(F.parseval E).integrable⟩ (col_good F m) (osc_hit F E m) (osc_null F E m)

theorem diff_projection (F : Frame) {E D : Experiment}
    (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) (m : Index) :
    Mean F.law (fun z => 2*(linear E z-linear D z)*unitCol m z)
      (Info.weight m.1 * Mellin.step E D m) := by
  refine ((projection F E m).sub (projection F D m)).congr (fun _ => by ring) ?_
  rw [Mellin.step,h m.2,d m.2,Experiment.b,Experiment.b,hp]
  ring
end ThreeSat.Binomial
