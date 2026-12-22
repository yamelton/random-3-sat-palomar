module
public import ThreeSat.Radar.Beam
import all ThreeSat.Radar.Beam
public import ThreeSat.Linear.Check
import all ThreeSat.Linear.Check
public import SatOperator
import all SatOperator
@[expose] public section


/-! Uniform real operator norm bounds for the proposed complex matrices. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

def scalarForm (A : Chart) (i j : ℕ) :=
  ∑ r ∈ range A.size, (part (beam A r).re i * part (beam A r).re j +
    part (beam A r).im i * part (beam A r).im j)

def slope (b : Bool) := (ceiling b:ℝ)/1000

def Action (A : Chart) (i : ℕ) (n : ℕ) (x : ℕ → ℝ) :=
  ∑ j ∈ range n, matrix (beam A i) j * (x j:ℂ)

def Limited (A : Chart) (n : ℕ) (c : ℝ) :=
  ∀ x : ℕ → ℝ, ∑ i ∈ range A.size, ‖Action A i n x‖^2 ≤ c * len n x

variable {b : Bool} {A : Chart} {i j n : ℕ}

theorem scalar_ok (A : Chart) (hi : i < n) (hj : j < n) :
    (↑(scalar (get (transpose n A) i) (get (transpose n A) j)):ℝ) =
      scalarForm A i j * 2^94 := by
  rw [scalar,transpose,arr_lookup _ hi,arr_lookup _ hj]
  dsimp only [column]
  rw [exact_tab,exact_tab]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sum,coord,Bool.false_eq_true,if_false,if_true,
    scalarForm,part,S,Int.cast_pow,Int.cast_ofNat,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem entry_ok (A : Chart) (b : Bool) (hi : i < n) (hj : j < n) :
    |(eye (slope b) i j - scalarForm A i j) -
      decode (gramTest b (transpose n A)) i j| ≤ 1/(Linear.norm:ℝ) := by
  let v : ℤ := (if i=j then ceiling b*2^94 else 0) -
    1000*scalar (get (transpose n A) i) (get (transpose n A) j)
  have he : (v:ℝ) = (eye (slope b) i j-scalarForm A i j)*Linear.norm*(1000*2^38:ℝ) := by
    dsimp only [v]
    rw [Int.cast_sub,Int.cast_mul,scalar_ok A hi hj]
    by_cases h : i = j <;> simp only [eye,h,if_true,if_false,slope,Linear.norm] <;> push_cast <;> ring
  have hw := floor_bounds v (show (0:ℤ)<1000*2^38 by norm_num)
  rw [he] at hw
  push_cast at hw
  rw [decode,← mul_div_cancel_right₀ (eye (slope b) i j - scalarForm A i j) norm_pos.ne',← sub_div]
  change |((eye (slope b) i j-scalarForm A i j) * (Linear.norm:ℝ) -
    (↑(v/(1000*2^38):ℤ):ℝ))/(Linear.norm:ℝ)| ≤ _
  rw [abs_div,abs_of_pos norm_pos]
  exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [hw.1,hw.2])
    norm_pos.le

theorem scalar_quad (n : ℕ) (A : Chart) (x : ℕ → ℝ) :
    quad n (scalarForm A) x = ∑ r ∈ range A.size, ‖Action A r n x‖^2 := by
  unfold scalarForm
  rw [quad_sum n _ (fun r i j =>
    part (beam A r).re i * part (beam A r).re j +
    part (beam A r).im i * part (beam A r).im j)]
  refine sum_congr rfl fun r _ => ?_
  rw [quad_add n (fun i j => part (beam A r).re i * part (beam A r).re j)
    (fun i j => part (beam A r).im i * part (beam A r).im j),quad_rank,quad_rank]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Action,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,matrix,
    mul_zero,sub_zero,zero_add,sq]

theorem limited (hn : n ≤ 200) (ht : opCheck b n A = true) :
    Limited A n (slope b) := by
  have hv : Good n (fun i j => eye (slope b) i j - scalarForm A i j) := by
    refine verified (s:=2^46) (e:=2^36) (h:=gramTest b (transpose n A))
      (r:=1/(Linear.norm:ℝ)) ht (fun _ hi _ hj => entry_ok _ _ hi hj) ?_
    have he : (n:ℝ) ≤ 200 := by exact_mod_cast hn
    norm_num [Linear.norm]; linarith only [he]
  intro x
  have hh := hv x
  rw [quad_sub,quad_eye,scalar_quad] at hh
  exact sub_nonneg.mp hh

end ThreeSat.Radar
