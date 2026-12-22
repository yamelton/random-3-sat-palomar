module
public import ThreeSat.Midpoint.Sets
import all ThreeSat.Midpoint.Sets
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Midpoint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights


open ThreeSat.Mesh


variable {a : Bool} {A : Chart} {i : ℕ} {G : Densities}

theorem point (ha : Sound a A) (hi : i < A.size) :
    |Grid D0 (pick A i)| ∈ Icc (1/1000:ℝ) 1000 := by
  let p := beam A i
  have hh : |1+2*(p.key.2:ℝ)| ≤ 364 := by
    exact_mod_cast (fits_ok (fit ha.valid.shape hi)).2.1
  have hl : (1:ℝ) ≤ |1+2*(p.key.2:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |1+2*p.key.2| by rw [abs_eq_max_neg]; omega)
  change |((1/2+(p.key.2:ℝ))/↑D0)| ∈ _
  rw [show (D0:ℝ) = 14 by norm_num [D0],
    show (1/2+(p.key.2:ℝ))/14=(1+2*(p.key.2:ℝ))/28 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<28)]
  constructor <;> linarith

theorem flip_freq (p : Key) :
    abscissa 14 (reflect p).2 = -abscissa 14 p.2 := by
  simp [abscissa,reflect]; ring

theorem flip_wt (a : Bool) (p : Key) :
    wt a D0 (reflect p) = wt a D0 p := by
  have he : mag (1+2*(reflect p).2) = mag (1+2*p.2) := by
    simp only [mag,reflect]; omega
  unfold wt; rw [he]; rfl

def paid (G : Densities) (a : Bool) (p : Key) :=
  if a then Mesh.s G 14 p * 2 else Mesh.t G 14 p

theorem paid_ok (hg : Canonical G) (a : Bool) {p : Key}
    (ht : |Grid D0 p| ∈ Icc (1/1000:ℝ) 1000) :
    Holds (weight a p) (paid G a p) := by
  have hw := (wt_ok hg (show 0<D0 by decide) ht a).scale (if a then 2 else 1)
  cases a <;> simp only [massAt,paid,D0,Bool.false_eq_true,if_false,if_true,Int.cast_one,
    Int.cast_ofNat,Nat.cast_ofNat,mul_one] at hw ⊢ <;> exact hw

theorem paid_nn (G : Densities) (a : Bool) (p : Key) : 0 ≤ paid G a p := by
  unfold paid; split
  · exact mul_nonneg (s_nn _ (by norm_num) _ _) (by norm_num)
  exact t_nn _ (by norm_num) _ _

theorem paid_le {p : Key} (ha : Sound a A) (hi : i < A.size)
    (h : Holds (weight a (pick A i)) (paid G a p)) :
    paid G a p ≤ eta (beam A i)^2 := by
  have he := ha.weight_ok
  simp only [upper,rangeAll,List.all_eq_true,List.mem_range,decide_eq_true_eq] at he
  have hu : ((weight a (pick A i)).hi:ℝ)*(W:ℝ)^2 ≤ ((beam A i).wt:ℝ)^2*D :=
    by exact_mod_cast he i hi
  rw [eta,div_pow,le_div_iff₀ (pow_pos W_pos 2)]
  apply le_of_mul_le_mul_right _ dpos
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h.high (sq_nonneg _)).trans hu

theorem direct (hg : Canonical G) (ha : Sound a A) (hi : i < A.size) :
    paid G a (pick A i) ≤ eta (beam A i)^2 :=
  paid_le ha hi (paid_ok hg a (point ha hi))

theorem reverse (hg : Canonical G) (ha : Sound a A) (hi : i < A.size) :
    paid G a (reflect (pick A i)) ≤ eta (beam A i)^2 := by
  refine paid_le ha hi ?_
  have hw := point ha hi
  have hv : |Grid D0 (reflect (pick A i))| ∈ Icc (1/1000:ℝ) 1000 := by
    simp only [Weights.Grid,show (D0:ℝ)=14 by norm_num [D0],flip_freq,abs_neg] at hw ⊢
    exact hw
  have hu := paid_ok hg a hv
  rw [weight,flip_wt] at hu
  exact hu

theorem total_first (hg : Canonical G) (ha : Sound true A) {n : ℕ} (hn : n ≤ A.size) :
    ∑ p ∈ both A n, Mesh.s G 14 p ≤ 40 := by
  rw [twice ha hn]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun i _ _ => sq_nonneg (eta (beam A i)))).trans (ha.sum_ok rfl))
  refine sum_le_sum fun i hi => ?_
  have hd := direct hg ha ((mem_range.mp hi).trans_le hn)
  have hr := reverse hg ha ((mem_range.mp hi).trans_le hn)
  simp only [paid,if_true] at hd hr
  linarith only [hd,hr]

end ThreeSat.Midpoint
