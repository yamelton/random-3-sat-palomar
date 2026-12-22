module
public import ThreeSat.Batch.Rounding
import all ThreeSat.Batch.Rounding
@[expose] public section


/-! Passing from the checked Gram residual to a positive form in
the original real entries. -/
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


def signed (A : Densities) (p q : Entry) :=
  truePair A false false p q - truePair A false true p q -
  truePair A true false p q + truePair A true true p q

def form (A : Densities) (L : Support) (a : Array ℤ) (i j : ℕ) :=
  main (Phase.lookup L i).1 (Phase.lookup a i) (Phase.lookup a j)
    (signed A (Phase.lookup L i) (Phase.lookup L j)) i j

theorem signs {x y z t : ℝ} {a b c d : ℤ}
    (hx : |x - scaled a| ≤ 3/10^9) (hy : |y - scaled b| ≤ 3/10^9)
    (hz : |z - scaled c| ≤ 3/10^9) (ht : |t - scaled d| ≤ 3/10^9) :
    |x-y-z+t - scaled (a-b-c+d)| ≤ 12/10^9 := by
  have he : scaled (a-b-c+d) = scaled a-scaled b-scaled c+scaled d := by
    simp only [scaled,Int.cast_add,Int.cast_sub,add_div,sub_div]
  rw [he,abs_le]
  rw [abs_le] at hx hy hz ht
  constructor <;> linarith

theorem result {A : Densities} (ha : Canonical A) (hw : Safe)
    {L : Support} {a : Array ℤ} (h : check L a (run L false false) (run L false true)
      (run L true false) (run L true true) = true)
    (hr : ∀ i < L.size, Ready (Phase.lookup L i))
    (hu : ∀ i < L.size, |readU (Phase.lookup a i)| ≤ 9)
    (hn : L.size = 336) :
    Linear.Good L.size (form A L a) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,hc⟩ := h
  refine Linear.verified (r:=3/10^6) hc ?_ ?_
  · intro i hi j hj
    refine entry_error _ _ _ _ _ _ (hu _ hi) (hu _ hj) ?_
    exact signs (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₁)
      (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₂)
      (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₃)
      (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₄)
  rw [hn]
  norm_num [slack,tol,Linear.norm]

end ThreeSat.Batch

