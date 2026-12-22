module
public import ThreeSat.Cascade.Columns
import all ThreeSat.Cascade.Columns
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


def highBase := R^2*S^2*Slope.unit

def highNum (B : Chart) (p v : Big) (b : Band) (s i j : ℕ) :=
  Linear.delta b.f i j * highBase - 2*val v (first+i/2)*val v (first+j/2)*
    cross B p s i j*Limit.scale

theorem delta_eq (a : ℤ) (i j : ℕ) : (Linear.delta a i j:ℝ) = eye (a:ℝ) i j := by
  by_cases h : i=j <;> simp [h,Linear.delta,eye]

theorem high_exact (B : Chart) (p v : Big) (b : Band) (s i j : ℕ) :
    lift (highNum B p v b s i j) (highBase*Limit.scale) =
    eye b.factor i j - mixedForm s (fees p) (rest B v) (rest B v) i j := by
  simp only [highNum,lift,Int.cast_sub,Int.cast_mul,sub_div]
  congr 1
  · rw [delta_eq]
    by_cases h : i=j <;> simp [h,eye,Band.factor,atRate,lift,highBase,R,S,Slope.unit]
    <;> ring
  simp only [cross,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,sum_div,mixedForm]
  refine sum_congr rfl fun l _ => ?_
  norm_num [fees,rest,coeff,radius,lift,highBase,Limit.scale,R,S,Slope.unit]
  ring

theorem round_norm (a : ℤ) {d : ℤ} (h : 0 < (d:ℝ)) :
    |lift a d - lift (a*Linear.norm/d) Linear.norm| ≤ 1/(Linear.norm:ℝ) := by
  have he := lift_round (a*Linear.norm) h norm_pos
  rw [abs_sub_comm]
  exact le_trans (le_of_eq (by
    simp only [lift,Int.cast_mul,mul_div_mul_right _ _ norm_pos.ne'])) he

theorem verify_matrix {n : ℕ} (hn : n ≤ 1000) {h : Grid} {M : Mat}
    (hc : Linear.check n h slack tol = true)
    (he : ∀ i < n, ∀ j < n, |M i j-Linear.decode h i j| ≤ 1/10^7) :
    Good n M := by
  apply verified hc he
  have hh : (n:ℝ) ≤ 1000 := by exact_mod_cast hn
  norm_num [slack,tol,Linear.norm]
  linarith only [hh]

theorem high_good {m s : ℕ} {B : Chart} {p v : Big} {b : Band}
    (hm : more m ≤ 400) (h : highCheck B m s b v p = true) :
    Good (more m) (fun i j => eye b.factor i j -
      mixedForm s (fees p) (rest B v) (rest B v) i j) := by
  apply verify_matrix (hm.trans (by decide)) h
  intro i hi j hj
  rw [← high_exact,Linear.decode,high]
  dsimp only
  rw [upper_eq B s p hi hj]
  refine (round_norm (highNum B p v b s i j)
    (show (0:ℝ) < ↑(highBase*Limit.scale) by norm_num [highBase,R,S,Slope.unit,Limit.scale])).trans ?_
  norm_num [Linear.norm]

end ThreeSat.Cascade
