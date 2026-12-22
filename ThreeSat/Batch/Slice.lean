module
public import ThreeSat.Batch.Aggregate
import all ThreeSat.Batch.Aggregate
@[expose] public section


/-! The sum of the absolute errors of one rounded vector suffices for
all matrix entries that use it, including entries far from the diagonal. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Batch

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure

open ThreeSat.Spectrum (Densities)


def sumAbs (f : ℕ → ℝ) := ∑ i ∈ range G, |f i|
def vec (v : Linear.Big) (i : ℕ) := value (Linear.val v i)
def tolRow : ℝ := 2/10^10

structure Tracks (v : Linear.Big) (f : ℕ → ℝ) : Prop where
  size : sumAbs (vec v) ≤ 2
  close : sumAbs (fun i => f i-vec v i) ≤ tolRow

theorem Tracks.total {v : Linear.Big} {f : ℕ → ℝ} (h : Tracks v f) : sumAbs f ≤ 3 := by
  have he : sumAbs f ≤ sumAbs (fun i => f i-vec v i)+sumAbs (vec v) := by
    rw [sumAbs,sumAbs,sumAbs,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  exact he.trans ((add_le_add h.close h.size).trans (by norm_num [tolRow]))

theorem all_lookup {α : Type} [Inhabited α] {T : Array α} {f : α → Bool}
    (h : T.all f = true) {i : ℕ} (hi : i < T.size) : f (Phase.lookup T i) = true := by
  rw [lookup_eq hi]; exact Array.all_eq_true.mp h i hi

theorem track_slice {A : Densities} {a b c : Bool} {m n : ℕ}
    (ha : Canonical A) (hm : m < orders a) (hn : n < orders a)
    (h : (slice (chart a) b c m n).ok = true) :
    Tracks (slice (chart a) b c m n).data (total A a b c m n) := by
  simp only [slice] at h ⊢
  let f (i : ℕ) := aggregate b c m n (Phase.lookup (chart a) i)
  let T := Phase.arr G f
  let v := T.map Batch.center
  have ht : T.size = G := size_arr _ _
  have hv : T.all fit = true ∧ (Linear.stats v G).1 ≤ 2*S := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using h
  change Tracks v (total A a b c m n)
  constructor
  · have hh := hv.2
    rw [Linear.sum_stats] at hh
    simp only [sumAbs,vec,value,abs_div,abs_of_pos s_pos,← sum_div,div_le_iff₀ s_pos]
    exact_mod_cast hh
  have he (i : ℕ) (hi : i ∈ range G) :
      |total A a b c m n i - vec v i| ≤ 2/S := by
    have hu := mem_range.mp hi
    have hh := all_lookup hv.1 (i:=i) (by rwa [ht])
    have hg : Linear.val v i = Batch.center (f i) := by
      have he (B : Array ℤ) : Linear.val B i = Phase.lookup B i := rfl
      rw [he]
      unfold v
      rw [lookup_map (i:=i) (T:=T) (by rwa [ht]),show T = Phase.arr G f from rfl,Phase.get _ hu]
    rw [vec,hg]
    rw [show T = Phase.arr G f from rfl,Phase.get _ hu] at hh
    exact center_error (subtotal ha hm hn hu) hh
  exact (sum_le_sum he).trans (by norm_num [G,S,tolRow])

end ThreeSat.Batch
