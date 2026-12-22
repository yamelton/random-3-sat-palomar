module
public import ThreeSat.Cascade.Config
import all ThreeSat.Cascade.Config
public import ThreeSat.Linear.Check
import all ThreeSat.Linear.Check
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind


open ThreeSat.Limit (atRate atH sizeD center)


def applyT (n : ℕ) (P : Mat) (x : Linear.Vec) (j : ℕ) :=
  ∑ i ∈ range n, P i j*x i

def mixedForm (s : ℕ) (q : Linear.Vec) (P R : Mat) (i j : ℕ) :=
  ∑ l ∈ range s, (2*q l)*(P i l*R j l)

def weightedSum (s : ℕ) (q x : Linear.Vec) :=
  ∑ l ∈ range s, (2*q l)*x l^2

variable {m n s : ℕ} {q p : Linear.Vec}

theorem mixed_quad (n s : ℕ) (q : Linear.Vec) (P : Mat) (x : Linear.Vec) :
    quad n (mixedForm s q P P) x = weightedSum s q (applyT n P x) := by
  unfold mixedForm
  rw [quad_sum n _ (fun l i j => 2*q l*(P i l*P j l))]
  exact sum_congr rfl fun l _ => by
    rw [quad_mul,quad_rank n (fun i => P i l)]; rfl

theorem weighted_mono (h : ∀ l < s, q l ≤ p l) (x : Linear.Vec) :
    weightedSum s q x ≤ weightedSum s p x := by
  exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h _ (mem_range.mp hl)) (by norm_num)) (sq_nonneg _)

theorem mixed_cross (n m s : ℕ) (q : Linear.Vec) (P R : Mat) (x y : Linear.Vec) :
    ∑ j ∈ range m, applyT n (mixedForm s q P R) x j * y j =
      ∑ l ∈ range s, 2*q l * applyT n P x l * applyT m R y l := by
  simp only [applyT,mixedForm,sum_mul,mul_sum]
  rw [sum_comm (s:=range s)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mixed_cost (n m s : ℕ) (q : Linear.Vec) (P R : Mat) (x y : Linear.Vec) :
    weightedSum s q (fun l => applyT n P x l + applyT m R y l) =
      quad n (mixedForm s q P P) x +
      2*(∑ j ∈ range m, applyT n (mixedForm s q P R) x j * y j) +
      weightedSum s q (applyT m R y) := by
  rw [mixed_cross,mixed_quad]
  simp only [weightedSum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem cross_le {f : ℝ} (hf : f < 1) (m : ℕ) (w y : Linear.Vec) :
    2*(∑ j ∈ range m, w j*y j) + f*len m y ≤
    len m w/(1-f)+len m y := by
  simp only [len,mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hd := sub_pos.mpr hf
  rw [← sub_le_iff_le_add,le_div_iff₀ hd]
  linarith only [sq_nonneg (w j-(1-f)*y j)]

theorem condense {f : ℝ} {R : Mat}
    (hf : f < 1) (h : Good m (fun i j => eye f i j - mixedForm s p R R i j))
    (hq : ∀ l < s, q l ≤ p l)
    (n : ℕ) (P : Mat) (x y : Linear.Vec) :
    weightedSum s q (fun l => applyT n P x l+applyT m R y l) ≤
      quad n (mixedForm s q P P) x + len m (applyT n (mixedForm s q P R) x)/(1-f) +
      len m y := by
  have he := h y
  rw [quad_sub,quad_eye,mixed_quad] at he
  rw [mixed_cost]
  linarith only [cross_le hf m (applyT n (mixedForm s q P R) x) y,he,
    weighted_mono hq (applyT m R y)]

end ThreeSat.Cascade

