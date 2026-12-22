module
public import ThreeSat.Slope.Estimate
import all ThreeSat.Slope.Estimate
public import ThreeSat.Midpoint.Grid
import all ThreeSat.Midpoint.Grid
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)


def samples (A B : Chart) (s : ℕ) (t : Phase.Table) (g zone : ℤ)
    (pol : Bool) (F : Phase.Table) : Sheet :=
  fun k =>
    let zz := Roll.forward left.size right.size s A B (Roll.first F) k
    arr s fun l =>
      compute canonical (catalog t) (ceils t g) pol zone (beam A k) (beam B l) (val zz l)

theorem sample_eq (A B : Chart) (r s : ℕ) (t : Phase.Table) (g zone : ℤ)
    (pol : Bool) (F : Phase.Table) :
    answer A left.size right.size r (grid canonical (catalog t) (ceils t g) pol zone
      A B left.size right.size r s F) =
      sheet A B left.size right.size r s (samples A B s t g zone pol F) := by
  rfl

variable {E H : Experiment} {ρ : ℝ≥0} {A B : Chart} {r s : ℕ} {t : Phase.Table}
    {g zone : ℤ} {X : Sheet} {z : Mat}

def Accurate (A B : Chart) (r s : ℕ) (E H : Experiment) (ρ : ℝ≥0)
    (z : Mat) (X : Sheet) :=
  ∀ i < r, ∀ j < s, Sound (rowLevel A B E ρ i j) (rowLevel A B H ρ i j)
    (Radar.root A B i j) (z i j) (get (X i) j)

theorem sample_ok (ha : Valid true A) (hb : Valid false B)
    (hr : r ≤ A.size) (hs : s ≤ B.size) (ht : Tint.Accurate E.warning ρ t)
    (h : E.Calibrated) (hρ : 2*(ρ:ℝ) ≤ 13)
    (hg : 2*(ρ:ℝ)*Polarized.height E.warning ≤ lift g R) (pol : Bool)
    (zone : ℤ) (F : Phase.Table) :
    Accurate A B r s E (anchor E pol) ρ (Roll.image A B s (Roll.first F))
      (samples A B s t g zone pol F) := by
  intro i hi j hj
  rw [samples,arr_lookup _ hj]
  exact compute_ok ht h hρ hg pol (fit ha.shape (hi.trans_le hr))
    (fit hb.shape (hj.trans_le hs)) zone _

theorem Accurate.price (h : Accurate A B r s E H ρ z X) :
    ∀ i < r, ∀ j < s, field X cq i j ∈ Icc (0:ℝ) 1 :=
  fun i hi j hj => (h i hi j hj).dom

theorem Accurate.sample (h : Accurate A B r s E H ρ z X)
    {u : Mat} {M : ℝ} (hc : Cap r s (U A B u) M)
    (hd : Cap r s (Roll.residue A B E H ρ z u) Roll.Ed) :
    Euclid.total r s (Midpoint.sampleGap A B E H ρ) ≤
      side r s X Roll.Ed + (2*(ρ:ℝ))*Euclid.dot left.size right.size (inverse A B r s X) u +
      ((2*(ρ:ℝ))^2/2)*energyQ r s (field X cq) (U A B u) +
      (2*(ρ:ℝ))*(Roll.Ed+Euclid.radius r s (field X cb))*M := by
  unfold inverse
  rw [← duality]
  apply estimate (by positivity) hc hd
  intro i hi j hj
  have he := h i hi j hj
  exact local_estimate he.dom (by positivity) he.nonneg
    (he.cost _ (by unfold Roll.residue; ring))

end ThreeSat.Slope

