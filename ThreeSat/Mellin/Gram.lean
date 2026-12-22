module
public import ThreeSat.Mellin.Powers
import all ThreeSat.Mellin.Powers
@[expose] public section


/-! The two scalar kernel identities suffice for the transform of
an arbitrary refinement. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


def kernel (y w : ℝ) := w * ent y + y * ent w - ent (y*w)
def pair (p q : Point) := kernel (X p) (X q) / (1-x p*x q)

theorem row_mem {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (i : ℕ) :
    y-y^(i+2) ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (by simpa using pow_le_pow_of_le_one hy.1 hy.2 (show 1 ≤ i+2 by omega)),
    (sub_le_self _ (pow_nonneg hy.1 _)).trans hy.2⟩

theorem kernel_sum {y w : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    HasSum (fun i => Info.weight i * (y-y^(i+2))*(w-w^(i+2))) (kernel y w) := by
  have hh : y*w ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hy.1 hw.1,mul_le_one₀ hy.2 hw.1 hw.2⟩
  apply ((((ent_sum hy).mul_left w).add ((ent_sum hw).mul_left y)).sub (ent_sum hh)).congr_fun
  intro i
  rw [fee,fee,fee,mul_pow]
  ring

theorem kernel_mem {y w : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    kernel y w ∈ Icc (0:ℝ) 1 := by
  have hn (i : ℕ) := mul_nonneg (Info.weight_pos i).le (row_mem hy i).1
  refine ⟨(kernel_sum hy hw).nonneg (fun i => mul_nonneg (hn i) (row_mem hw i).1),
    hasSum_le (fun i => ?_) (kernel_sum hy hw) weight_sum⟩
  exact (mul_le_of_le_one_right (hn i) (row_mem hw i).2).trans
    (mul_le_of_le_one_right (Info.weight_pos _).le (row_mem hy i).2)

@[fun_prop] theorem pair_m : Measurable (fun z : Duo => pair z.1 z.2) := by
  unfold pair kernel ent; fun_prop

theorem pair_int (E D : Experiment) :
    Integrable (fun z : Duo => pair z.1 z.2) (E.law.prod D.law) := by
  apply (E.finite.comp_fst D.law).mono' pair_m.aestronglyMeasurable
  apply ae_of_all
  intro z
  have hk := kernel_mem (Xr z.1) (Xr z.2)
  have he : 1-x z.1 ≤ 1-x z.1*x z.2 := sub_le_sub_left
    (mul_le_of_le_one_right (xr _).1 (xr _).2.le) 1
  rw [pair,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hk.1 ((xp _).le.trans he)),xGap,← one_div]
  exact div_le_div₀ zero_le_one hk.2 (xp _) he

theorem pair_sum (p q : Point) :
    HasSum (fun m : Index => Info.weight m.1 *
      ((X p-X p^(m.1+2))*x p^m.2)*((X q-X q^(m.1+2))*x q^m.2)) (pair p q) := by
  have hw := Stability.mul_mem (xr p) (Ico_subset_Icc_self (xr q))
  have hs := hasSum_geometric_of_lt_one hw.1 hw.2
  have hk := kernel_sum (Xr p) (Xr q)
  have hp := hk.summable.mul_of_nonneg hs.summable
    (fun i => mul_nonneg (mul_nonneg (Info.weight_pos i).le (row_mem (Xr p) _).1)
      (row_mem (Xr q) _).1) (fun _ => pow_nonneg hw.1 _)
  rw [pair,div_eq_mul_inv]
  apply (hk.mul hs hp).congr_fun
  intro m
  rw [mul_pow]; ring

theorem pair_eq (E : Experiment) :
    (∫ z, pair z.1 z.2 ∂E.law.prod E.law) = E.square := by
  have hx (m : Index) : Mean E.law (fun p => (X p-X p^(m.1+2))*x p^m.2)
      (E.deficit m.1 m.2) :=
    ((E.c_mean 1 m.2).sub (E.c_mean (m.1+2) m.2)).congr (fun _ => by simp [Info.mixed,sub_mul])
  have hs := positive_sum (fun m => ((hx m).prod (hx m)).scale (Info.weight m.1))
    (fun m z => mul_nonneg (Info.weight_pos _).le (mul_nonneg
      (mul_nonneg (row_mem (Xr _) _).1 (pow_nonneg (xr _).1 _))
      (mul_nonneg (row_mem (Xr _) _).1 (pow_nonneg (xr _).1 _))))
    (pair_int E E) (fun z => (pair_sum z.1 z.2).congr_fun fun _ => (mul_assoc _ _ _).symm)
  simpa only [sq] using hs.unique (E.square_sum.congr_fun fun _ => by rw [sq])

structure Frame where
  σ : Measure Front
  τ : Measure Rear
  [sf : SFinite σ]
  [sr : SFinite τ]
  front : ∀ {y w : ℝ}, y ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 →
    Integrable (fun s => atom s (1-y)*conj (atom s (1-w))) σ ∧
    (∫ s, atom s (1-y)*conj (atom s (1-w)) ∂σ) = (kernel y w:ℂ)
  cancel : ∀ {y w : ℝ}, y ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 →
    (∫ s, atom s (1-y)*atom s (1-w) ∂σ) = 0
  rear : ∀ {x v : ℝ}, x ∈ Ico (0:ℝ) 1 → v ∈ Ico (0:ℝ) 1 →
    Integrable (fun t => wave t.val (1-x)*conj (wave t.val (1-v))) τ ∧
    (∫ t, wave t.val (1-x)*conj (wave t.val (1-v)) ∂τ) = (((1-x*v)⁻¹:ℝ):ℂ)

attribute [instance] Frame.sf Frame.sr

end ThreeSat.Mellin
