module
public import Unified.MellinCenter
import all Unified.MellinCenter
@[expose] public section


/-! The two signed insertions can be projected separately, including the
two equal-sign terms. The operation commutes with the background. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause
variable {Q R : Law} {d : ℕ} {ρ : ProbabilityMeasure UnitI} {r : ℝ} {f g : Pair → ℝ}
  {μ : Measure Pair}

theorem Controlled.add (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun z => f z + g z) := by
  obtain ⟨K,hk,ek⟩ := hf.bound
  obtain ⟨L,hl,el⟩ := hg.bound
  refine ⟨hf.meas.add hg.meas,K+L,add_nonneg hk hl,fun z => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ek z) (el z))

theorem Controlled.scale (hf : Controlled f) (t : ℝ) :
    Controlled (fun z => t * f z) := by
  obtain ⟨K,hk,ek⟩ := hf.bound
  refine ⟨measurable_const.mul hf.meas, |t| * K,mul_nonneg (abs_nonneg _) hk,fun z => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ek z) (abs_nonneg _)

theorem shift_add (hf : Controlled f) (hg : Controlled g) (hu : Integrable gauge μ) :
    shift μ (fun z => f z + g z) = fun z => shift μ f z + shift μ g z := by
  funext z
  exact integral_add ((hf.translate z).integrable hu) ((hg.translate z).integrable hu)

theorem shift_scale (μ : Measure Pair) (f : Pair → ℝ) (t : ℝ) :
    shift μ (fun z => t * f z) = fun z => t * shift μ f z := by
  funext z
  exact integral_const_mul _ _

def both (p : Square) (f : Pair → ℝ) (z : Pair) :=
  1/2 * (f (merge (p,0) z) + f (merge (0,p) z))

def project (p : Square) (f : Pair → ℝ) (z : Pair) :=
  center (fun q => both q f z) p

theorem Controlled.both (hf : Controlled f) (p : Square) :
    Controlled (PoissonMix.both p f) :=
  ((hf.translate (p,0)).add (hf.translate (0,p))).scale (1/2)

theorem Controlled.project (hf : Controlled f) (p : Square) :
    Controlled (PoissonMix.project p f) :=
  (hf.both p).sub ((hf.both (p.1,0)).add
    (((hf.both (p.1,1)).sub (hf.both (p.1,0))).scale (p.2:ℝ)))

theorem shift_both (hf : Controlled f) (hu : Integrable gauge μ) (p : Square) :
    shift μ (both p f) = both p (shift μ f) := by
  unfold both
  rw [shift_scale,shift_add (hf.translate _) (hf.translate _) hu]
  simp only [shift,merge_assoc]

theorem shift_project (hf : Controlled f) (hu : Integrable gauge μ) (p : Square) :
    shift μ (project p f) = project p (shift μ f) := by
  unfold project center
  rw [shift_sub (hf.both _) ((hf.both _).add (((hf.both _).sub (hf.both _)).scale _)) hu,
    shift_add (hf.both _) (((hf.both _).sub (hf.both _)).scale _) hu,shift_scale,
    shift_sub (hf.both _) (hf.both _) hu]
  simp only [shift_both hf hu]

theorem project_diff (hf : Controlled f) {ν : Measure Pair}
    (hu : Integrable gauge μ) (hv : Integrable gauge ν) (p : Square) :
    project p (diff μ ν f) = diff μ ν (project p f) := by
  unfold diff
  rw [shift_project hf hv,shift_project hf hu]
  funext z
  simp only [project,center,both]
  ring

theorem kick_both (d : ℕ) (hp : PriorSurvival Q) (hf : Controlled f) (z : Pair) :
    shift (kick d Q) f z = ∫ p, both p f z ∂(warning d Q : Measure Square) := by
  have hi : Integrable W (warning d Q : Measure Square) :=
    (integrable_const 1).add (hp.starClause Q (d-1)).2
  obtain ⟨K,_,k⟩ := (hf.translate z).bound
  have a : Integrable (fun p => f (merge z (p,0))) (warning d Q : Measure Square) :=
    ((hi.mul_const (W 0)).const_mul K).mono'
      ((hf.translate z).meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact k (p,0))
  have b : Integrable (fun p => f (merge z (0,p))) (warning d Q : Measure Square) :=
    ((hi.const_mul (W 0)).const_mul K).mono'
      ((hf.translate z).meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact k (0,p))
  rw [kick_eq d hp hf]
  simp only [both,fun p : Square => merge_comm (p,0) z,fun p : Square => merge_comm (0,p) z]
  rw [integral_const_mul,integral_add a b]
  simp [addLeft,insert,merge,glue_zero]

theorem diff_project (d : ℕ) (hp : PriorSurvival Q) (hr : PriorSurvival R)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) (hf : Controlled f) (z : Pair) :
    diff (kick d Q) (kick d R) f z = signed d Q R (fun p => project p f z) := by
  rw [diff,kick_both d hp hf,kick_both d hr hf]
  obtain ⟨K,_,k⟩ := (hf.translate z).bound
  refine signed_center d hp hr hQ hR (u:= fun p => both p f z) ?_ (K:=K * W 0) ?_
  · have m := hf.meas
    unfold both merge
    have mg := glue_m
    fun_prop
  · intro p
    dsimp only
    rw [both,merge_comm (p,0),merge_comm (0,p),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have a := k (p,0)
    have b := k (0,p)
    simp only [gauge,mul_comm (W p)] at a b
    nlinarith [abs_add_le (f (merge z (p,0))) (f (merge z (0,p)))]

theorem double_project (d : ℕ) (hp : PriorSurvival Q) (hr : PriorSurvival R)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) (hf : Controlled f) (z : Pair) :
    diff (kick d Q) (kick d R) (diff (kick d Q) (kick d R) f) z =
      signed d Q R (fun p => signed d Q R (fun q => project q (project p f) z)) := by
  rw [diff_project d hp hr hQ hR (hf.diff (kick_gauge d hp) (kick_gauge d hr))]
  simp only [project_diff hf (kick_gauge d hp) (kick_gauge d hr),
    fun p => diff_project d hp hr hQ hR (hf.project p)]

end Stationarity.PoissonMix
