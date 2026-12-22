module
public import BypassFinite.Profile
import all BypassFinite.Profile
public import ThreeSat.Coordinate.Tighter
import all ThreeSat.Coordinate.Tighter
@[expose] public section


/-! Payment of the additional balanced term. We keep its coefficient
explicit so that no parameter-dependent limit theorem is needed. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open ThreeSat.Tree ThreeSat.Polarized ThreeSat.Reference ThreeSat.Coordinate
open scoped NNReal Classical Topology
noncomputable section

namespace BypassFinite

def sharedPart (E : Experiment) (n : ℕ) (p : Pair) : ℝ :=
  short n (U (balance p)) (W (balance p)) E

def sharedFull (E : Experiment) (p : Pair) : ℝ :=
  full (U (balance p)) (W (balance p)) E

def value (P : Process) (E : Experiment) (t : ℝ) : ℝ :=
  (∫ p, BypassNext.fullValue E p ∂P.data.law) +
  delta t * (∫ p, sharedFull E p ∂P.data.law)

def partialSum (P : Process) (E : Experiment) (t : ℝ) (n : ℕ) : ℝ :=
  (∫ p, BypassNext.partialValue E n p ∂P.data.law) +
  delta t * (∫ p, sharedPart E n p ∂P.data.law)

section
variable (P : Process) (E : Experiment) (t : ℝ)

theorem shared_int (n : ℕ) : Integrable (sharedPart E n) P.data.law := by
  refine (integrable_const (inv E)).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (((short_m E n).comp (U_measurable.prodMk W_measurable)).comp
      bal_m).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact short_bound (legal (balance p)) E n

theorem form_limit : Tendsto (partialSum P E t) atTop (𝓝 (value P E t)) := by
  have hh : Tendsto (fun n => ∫ p, sharedPart E n p ∂P.data.law)
      atTop (𝓝 (∫ p, sharedFull E p ∂P.data.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => inv E)
      (fun n => (shared_int P E n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · rw [Real.norm_eq_abs]
      exact short_bound (legal (balance p)) E n
    · exact short_lim (legal (balance p)) E
  exact (BypassNext.main_limit P E).add (hh.const_mul _)

theorem part_major (ht : 0 ≤ t) (n : ℕ) (p : Pair) :
    BypassNext.partialValue E n p + delta t * sharedPart E n p ≤
      ∑ i ∈ range n, ∑ j ∈ range n,
        ((BypassNext.test j p + BypassNext.test j p.swap)/2 + delta t * sharedTest j p) *
        (Info.weight i * E.deficit i j ^ 2 / BypassNext.hvec j) := by
  refine (add_le_add (BypassNext.finite_major E n p)
    (mul_le_mul_of_nonneg_left (BypassNext.short_upper (legal (balance p)) E n)
      (delta_nonneg ht))).trans_eq ?_
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sharedTest,show W (balance p) = U (balance p) by rfl]
  ring

theorem partial_major (ht : 0 ≤ t) (n : ℕ) :
    β * partialSum P E t n ≤
      ∑ i ∈ range n, ∑ j ∈ range n, Info.weight i * multiplier P t j * E.deficit i j ^ 2 := by
  have htest (j : ℕ) : Mean P.data.law
      (fun p => (BypassNext.test j p + BypassNext.test j p.swap)/2 + delta t * sharedTest j p)
      (profile P t j) := by
    have hh := BypassNext.test_mean P j
    refine (((hh.add hh.swap).div 2).add ((shared_mean P j).scale (delta t))).congr
      (fun _ => rfl) ?_
    unfold profile
    ring
  have hd := Mean.finite_sum (range n) (fun i _ => Mean.finite_sum (range n) fun j _ =>
    (htest j).mul (Info.weight i * E.deficit i j ^ 2 / BypassNext.hvec j))
  have hs := (Mean.of_int (BypassNext.partial_int P E n)).add
    ((Mean.of_int (shared_int P E n)).scale (delta t))
  refine (mul_le_mul_of_nonneg_left (hs.mono hd (part_major E t ht n)) β_pos.le).trans_eq ?_
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold multiplier
  ring
end

theorem form_bound (hprice : PriceClaim) (hs : SharedClaim)
    {P : Process} [P.data.Bounds] (hg : Good coarse)
    (hv : BypassNext.Profile.verify den coarse = true)
    (ha : Reference.Accurate P.data.μ coarse (22/10^11))
    {E : Experiment} (hp : E.prior = P.data.ν) (h : E.Calibrated)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {d : Plan} (hj : d.J = 6)
    {C : ℕ → ℕ → ℝ} (hd : d.Valid (fun _ => ratio t) C) :
    β * value P E.warning t ≤
      4*E.cost - (d.Y * d.linear E.warning - d.charge (fun _ => ratio t) C) := by
  obtain ⟨hn,hs₀,hs₁⟩ := profile_controls hs hg hv ha ht
  have hc : ∀ j, j < d.J → E.b (j+1) ≤ B j := by
    intro j h'
    exact moment_high hp (j+1) (by omega) (by omega)
  have he : ∀ j, d.J ≤ j → multiplier P t j * E.b (j+1) ≤ 1 := by
    rw [hj]
    simpa only [Experiment.b,hp] using hs₁
  have hu := hprice E h d _ _ hd hc (multiplier P t) hn (hj.symm ▸ hs₀) he
  refine le_of_tendsto ((form_limit P E.warning t).const_mul _) ?_
  filter_upwards [eventually_ge_atTop (2^d.N), eventually_ge_atTop d.J] with n hl hr
  exact (partial_major P E.warning t ht.1 n).trans (hu n hl hr)

#print axioms form_bound
end BypassFinite
