module
public import MeasurePort
public import BypassFinite.Form
import all BypassFinite.Form
public import BypassLow.Next.Low
import all BypassLow.Next.Low
@[expose] public section


/-! Convexity yields a single affine increase in the coefficient of the
balanced contribution. Its interpolation parameter will be the height. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open ThreeSat.Tree (Process)
open ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin ThreeSat.Polarized
open scoped NNReal Classical Topology
noncomputable section

namespace BypassFinite

def blend (t : ℝ) (E : Experiment) (r : ℝ≥0) (u : Rear) :=
  BypassNext.blend E r u + delta t * exp (level E r unit (erase u))

theorem exp_end : exp (β*(197/10000)) ≤ 129/100 := by
  let u := β*(197/10000)/16
  have hh : exp u ≤ 1/(1-u) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num [β,u]) (by norm_num [β,u])
  rw [show β*(197/10000) = (16:ℕ)*u by norm_num [β,u], Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos u).le hh 16).trans (by norm_num [u,β])

theorem exp_cap {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    3/10 * exp (β*knot t) ≤ 171/480 + delta t := by
  have he := convexOn_exp.2 (mem_univ (β*(133/10000))) (mem_univ (β*(197/10000)))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at he
  rw [show (1-t)*(β*(133/10000))+t*(β*(197/10000)) = β*knot t by unfold knot; ring] at he
  have h₀ := mul_le_mul_of_nonneg_left BypassNext.exp_cap (sub_nonneg.mpr ht.2)
  have h₁ := mul_le_mul_of_nonneg_left exp_end ht.1
  unfold delta
  linarith only [he,h₀,h₁]

variable {E : Experiment} {r : ℝ≥0} {t : ℝ}

theorem soft_cap (hr : 2*(r:ℝ) ≤ β) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : height E ≤ knot t) (s : Front) (u : Rear) :
    3/10 * exp (level E r s u) ≤
      (171/480 + delta t) * exp (level E r unit (erase u)) := by
  have hk : 0 ≤ knot t := by unfold knot; have := ht.1; positivity
  have hd : 2*(r:ℝ)*height E ≤ β*knot t :=
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) r.coe_nonneg)).trans
      (mul_le_mul_of_nonneg_right hr hk)
  have he := exp_le_exp.mpr ((level_up E r s u).trans (add_le_add_right hd _))
  rw [add_comm,exp_add] at he
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3/10)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_cap ht) (exp_pos _).le

theorem pointwise (hr : 2*(r:ℝ) ≤ β) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : height E ≤ knot t) (z : Node) :
    charge E r z ≤ (r:ℝ)^2*(blend t E r z.2 * raw E z) := by
  refine (BypassNext.chord _ _).trans ?_
  have he := soft_cap hr ht hh z.1 z.2
  have hd : level E r z.1 z.2-level E r unit z.2 = 2*(r:ℝ)*linear E z := by
    simp only [level,linear,osc,Complex.sub_re]; ring
  rw [hd]
  have hw := mul_le_mul_of_nonneg_left he (sq_nonneg (2*(r:ℝ)*linear E z))
  unfold raw blend BypassNext.blend
  linarith only [hw]

theorem blend_mean {P : Process} (h : E.Calibrated) (hp : (E.sign r).prior = P.data.μ.map lack)
    (F : Frame) (t : ℝ) :
    Mean F.law (fun z => blend t E r z.2 * raw E z) (value P E t) := by
  letI : IsProbabilityMeasure (P.data.law.map balance) :=
    Measure.isProbabilityMeasure_map bal_m.aemeasurable
  have hb := averaged F E (expect_balanced h hp)
  have hm := (full_int E (P.data.law.map balance)).aestronglyMeasurable
  rw [integral_map bal_m.aemeasurable hm] at hb
  refine ((BypassNext.blend_mean h hp F).add (hb.scale (delta t))).congr ?_ rfl
  intro z
  unfold blend
  ring

def FormControl (P : Process) (E : Experiment) : Prop :=
  ∃ t ∈ Icc (0:ℝ) 1, height E.warning ≤ knot t ∧ β * value P E.warning t ≤ 4*E.cost

theorem low_of_control {P : Process} {a : ℝ} (F : Frame)
    (hr : 2*(P.rate:ℝ) ≤ (1-1/30000)*β)
    (hl : 63/10 ≤ (P.rate:ℝ)) (he : (P.rate:ℝ) = 3*a/2)
    (hk₀ : E.hidden ^ 2 ≤ 15*E.cost)
    (hp : E.prior = P.data.ν) (h : E.Calibrated) (hc : FormControl P E) :
    E.difference P.rate a ≤ -(8/10^6)*Gap.distance E^2 := by
  obtain ⟨t,ht,hh,hc⟩ := hc
  have upper_rate : 2*(P.rate:ℝ) ≤ β := hr.trans (by linarith only [β_pos])
  have hd := blend_mean (E:=E.warning) (h.power 1) (Experiment.field_prior hp) F t
  have hu := (site_mean F E.warning P.rate).mono
    (hd.scale ((P.rate:ℝ)^2)) (pointwise upper_rate ht hh)
  have hn := hd.nonneg fun z => by
    have := delta_nonneg ht.1
    rw [Polarized.raw,blend,BypassNext.blend,show 2*linear E.warning z*linear E.warning z =
      2*linear E.warning z^2 by ring]
    positivity
  have hx := mul_le_mul_of_nonneg_right hr hn
  rw [mul_assoc (1-1/30000)] at hx
  have hk := hx.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hs : Gap.distance E ^ 2 ≤ E.hidden ^ 2 :=
    pow_le_pow_left₀ (Gap.distance_nonneg h) (min_le_right _ _) _
  have hb : 0 ≤ E.cost := by linarith only [hk₀, sq_nonneg E.hidden]
  rw [Experiment.identity h hp he,Experiment.field]
  linarith only [hu,mul_le_mul_of_nonneg_left hk P.rate.coe_nonneg,
    mul_le_mul_of_nonneg_right hl hb,hb,hs,hk₀]

#print axioms exp_cap
#print axioms low_of_control

end BypassFinite
