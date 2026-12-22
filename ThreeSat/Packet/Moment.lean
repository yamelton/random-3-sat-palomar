module
public import ThreeSat.Packet.Kernels
import all ThreeSat.Packet.Kernels
@[expose] public section


/-! Applying the normalized kernel estimates under a law of observations. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil ThreeSat.Enclosure
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Coordinate ThreeSat.Tree ThreeSat.Mellin
open scoped NNReal

def Budget (E : Experiment) (n : ℕ) (u : ℝ) :=
  ∃ v, Mean E.law (fun p => xGap p ^ n) v ∧ v ≤ u

namespace Budget
variable {E D : Experiment} {u v : ℝ} {m n : ℕ}

theorem first {P : ThreeSat.Tree.Process} (hp : E.prior = P.data.ν) : Budget E 1 (14/3) := by
  refine ⟨Coordinate.inv E,?_,inverse hp⟩
  simpa only [pow_one] using! Mean.of_int E.finite

theorem mono (h : Budget E m u) (hu : u ≤ v) : Budget E m v := by
  obtain ⟨c,hc,he⟩ := h; exact ⟨c,hc,he.trans hu⟩

theorem nn (h : Budget E m u) : 0 ≤ u := by
  obtain ⟨c,hc,he⟩ := h
  exact (hc.nonneg fun p => pow_nonneg (xg p).le _).trans he

theorem product (h : Budget E m u) (k : Budget D n v) :
    Budget (E.product D) (m+n) (u*v) := by
  have hn := h.nn
  obtain ⟨r,hr,hu⟩ := h
  obtain ⟨s,hs,hv⟩ := k
  let f (p : Point) := xGap p ^ (m+n)
  have hf : Measurable f := xGap_meas.pow_const _
  have hb (p : Point × Point) : f (conjunction p) ≤ xGap p.1 ^ m * xGap p.2 ^ n := by
    have hh : xGap (conjunction p) ≤ xGap p.2 := by
      convert! conjunction_gap (p.2,p.1) using 1
      change (1-x p.1*x p.2)⁻¹ = (1-x p.2*x p.1)⁻¹
      rw [mul_comm (x p.1)]
    rw [show f (conjunction p)=_ from pow_add (xGap (conjunction p)) m n]
    exact mul_le_mul (pow_le_pow_left₀ (xg _).le (conjunction_gap _) _)
      (pow_le_pow_left₀ (xg _).le hh _) (pow_nonneg (xg _).le _) (pow_nonneg (xg _).le _)
  have hh : Integrable f (E.product D).law := by
    rw [Experiment.product]
    dsimp
    rw [integrable_map_measure hf.aestronglyMeasurable conjunction_meas.aemeasurable]
    apply (hr.prod hs).integrable.mono' (hf.comp conjunction_meas).aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (show 0 ≤ f (conjunction p)
        from pow_nonneg (xg _).le _)]; exact hb p
  refine ⟨_,Mean.of_int hh,?_⟩
  have hh' := hh
  change Integrable f ((E.law.prod D.law).map conjunction) at hh'
  rw [integrable_map_measure hf.aestronglyMeasurable conjunction_meas.aemeasurable] at hh'
  change (∫ p, f p ∂(E.law.prod D.law).map conjunction) ≤ _
  rw [integral_map conjunction_meas.aemeasurable hf.aestronglyMeasurable]
  exact ((Mean.of_int hh').mono (hr.prod hs) hb).trans
    (mul_le_mul hu hv (hs.nonneg fun p => pow_nonneg (xg p).le _) hn)

end Budget

def W (i j : ℕ) := w left i * w right j
def T (i j : ℕ) := s left i * s right j
def F (i j : ℕ) := T i j * (amp left i * amp right j)
def n (i : ℕ) := deg left i
def l (j : ℕ) := deg right j
def C (E : Experiment) (i j : ℕ) := E.c (n i) (l j)
def value (E : Experiment) (b : Bool) :=
  ∑ i ∈ range left.size, ∑ j ∈ range right.size,
    (coef left b i * coef right b j)*(E.c 1 (l j) - C E i j)

theorem sample_mean (E : Experiment) (b : Bool) :
    Mean E.law (sample b) (value E b) := by
  let f (i j : ℕ) (p : Point) := (coef left b i * coef right b j) *
    (mixed 1 (l j) p - mixed (n i) (l j) p)
  have hw (i j : ℕ) : Mean E.law (f i j)
      ((coef left b i * coef right b j)*(E.c 1 (l j) - C E i j)) :=
    ((E.c_mean _ _).sub (E.c_mean _ _)).scale _
  refine (Mean.finite_sum (range left.size) (fun i _ =>
    Mean.finite_sum (range right.size) (fun j _ => hw i j))).congr ?_
  intro p
  simp only [sample,rule,neg_mul,sum_mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [f,base,mixed,n,l,pow_one,if_true,Bool.false_eq_true,if_false]; ring

theorem integrate {E : Experiment} {b : Bool} {v u : ℝ} (hb : Budget E (depth b) u)
    (hv : Mean E.law (pointValue b) v) :
    |value E b - v| ≤ allowance b * u := by
  obtain ⟨c,hc,hu⟩ := hb
  have he := hc.scale (allowance b)
  have hs := (sample_mean E b).sub hv
  refine (abs_le.mpr ⟨?_,?_⟩).trans (mul_le_mul_of_nonneg_left hu ?_)
  · linarith only [((hv.sub (sample_mean E b)).mono he fun p =>
      by linarith only [(abs_le.mp (product_ok b p)).1])]
  · exact hs.mono he (fun p => (abs_le.mp (product_ok b p)).2)
  · cases b <;> norm_num [allowance]

end ThreeSat.Packet

