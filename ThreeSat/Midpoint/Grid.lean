module
public import ThreeSat.Midpoint.Reflect
import all ThreeSat.Midpoint.Reflect
public import ThreeSat.Midpoint.Loss
import all ThreeSat.Midpoint.Loss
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


variable {A B : Chart} {i j n m : ℕ} {G : Densities} {k : ℤ}

theorem paid_pair (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hi : i < A.size) (hj : j < B.size) :
    Mesh.s G 14 (pick A i) * Mesh.t G 14 (pick B j) +
    Mesh.s G 14 (reflect (pick A i)) * Mesh.t G 14 (reflect (pick B j))
    ≤ Radar.root A B i j^2 := by
  have he := mul_le_mul (direct hg ha hi) (direct hg hb hj) (paid_nn _ _ _) (sq_nonneg _)
  have hr := mul_le_mul (reverse hg ha hi) (reverse hg hb hj) (paid_nn _ _ _) (sq_nonneg _)
  simp only [paid,if_true,Bool.false_eq_true,if_false] at he hr
  rw [Radar.root,mul_pow]
  linarith only [he,hr]

def sampleGap (A B : Chart) (E D : Experiment) (r : ℝ≥0) (i j : ℕ) :=
  Radar.root A B i j^2 * Mellin.gap (rowLevel A B E r i j) (rowLevel A B D r i j)

theorem kept_le (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hn : n ≤ A.size) (hm : m ≤ B.size) (he : m%2=0) (E D : Experiment) (r : ℝ≥0) :
    kept G 14 (liftAt E.warning D.warning r) (both A n) (simple B m) ≤
      Euclid.total n m (sampleGap A B E D r) := by
  rw [kept,twice ha hn,Euclid.total]
  refine sum_le_sum fun i hi => ?_
  rw [plain hb hm,fold_second hb hm he,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [flip_gap,← add_mul]
  have hw := paid_pair hg ha hb ((mem_range.mp hi).trans_le hn) ((mem_range.mp hj).trans_le hm)
  simp only [sampleGap,rowLevel,colS,colT,show (D0:ℝ)=14 by norm_num [D0]]
  exact mul_le_mul_of_nonneg_right hw (Mellin.gap_nonneg _ _)


theorem grid (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hc : covers A B n m k = true) {E D : Experiment} {r : ℝ≥0}
    (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (hs : Safe E.warning r) :
    (∫ z, liftAt E.warning D.warning r z ∂(frame G).law) ≤
      Euclid.total n m (sampleGap A B E D r) + (k:ℝ)/10^12 := by
  obtain ⟨hn,hm,he,_⟩ := of_decide_eq_true hc
  have hw : E.warning.prior = D.warning.prior := by
    rw [Experiment.warning_prior,Experiment.warning_prior,hp]
  have hv : CoversPowers E.warning r (fun _ => 1) :=
    fun j => exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (prior_le _ (by positivity))))
  have hb' : HasSum (fun j => (1:ℝ)*Mesh.mass j) 1 :=
    by simpa only [one_mul] using mass_series
  exact (grid_bound (h.power 1) (d.power 1) hw hs hg (by norm_num : (0:ℝ)<14)
    hv hb' (both A n) (simple B m)).trans
    (add_le_add (kept_le hg ha hb hn hm he E D r) (loss_bound hg ha hb hc))

end ThreeSat.Midpoint

