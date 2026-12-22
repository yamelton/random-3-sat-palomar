module
public import Unified.MellinAverage
import all Unified.MellinAverage
@[expose] public section


/-! The finite table of the actual mixed experiment. Its diagonal
second differences reduce to exactly two signed insertions on top of
a fixed background. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause Function
variable {Q R : Law} {d : ℕ} {f g : Pair → ℝ} {μ ν : Measure Pair} [SFinite μ] [SFinite ν]

theorem Controlled.iter (hf : Controlled f) (hu : Integrable gauge μ) (n : ℕ) :
    Controlled ((shift μ)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [iterate_succ_apply']; exact ih.step hu

theorem iter_sub (hf : Controlled f) (hg : Controlled g) (hu : Integrable gauge μ) (n : ℕ) :
    (shift μ)^[n] (fun z => f z - g z) =
      fun z => ((shift μ)^[n] f) z - ((shift μ)^[n] g) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',ih]
    exact shift_sub (hf.iter hu n) (hg.iter hu n) hu

theorem iter_comm (hf : Controlled f) (hu : Integrable gauge μ)
    (hv : Integrable gauge ν) (n : ℕ) :
    (shift μ)^[n] (shift ν f) = shift ν ((shift μ)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    exact commute (hf.iter hu n) hu hv

theorem iter_swap (hf : Controlled f) (hu : Integrable gauge μ)
    (hv : Integrable gauge ν) (i j : ℕ) :
    (shift μ)^[i] ((shift ν)^[j] f) = (shift ν)^[j] ((shift μ)^[i] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply',iter_comm (hf.iter hv j) hu hv,ih]

theorem translate_iter (μ : Measure Pair) (f : Pair → ℝ) (z : Pair) (i : ℕ) :
    (shift μ)^[i] (fun y => f (merge z y)) =
      fun w => ((shift μ)^[i] f) (merge z w) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    funext w
    simp only [shift,merge_assoc]

theorem conditioned_iter (d : ℕ) (hp : PriorSurvival Q) (h : Controlled f) (i : ℕ) :
    conditioned d Q f i = ((shift (kick d Q))^[i] f) 0 := by
  induction i generalizing f with
  | zero =>
    simp [conditioned,pairLaw,fixedRow,Measure.dirac_prod]
    rw [Measure.map_dirac (show Measurable (Prod.mk ((0,0):Square) : Square → Pair) by fun_prop),
      integral_dirac]
    rfl
  | succ i ih =>
    rw [shift_conditioned d hp h,iterate_succ_apply,ih (h.step (kick_gauge d hp))]

theorem combine_iter (d : ℕ) (hp : PriorSurvival Q) (hr : PriorSurvival R) (i j : ℕ) :
    combine d Q R i j =
      ((shift (kick d Q))^[i] ((shift (kick d R))^[j] site)) 0 := by
  have E (z : Pair) : conditioned d R (fun y => site (merge z y)) j =
      ((shift (kick d R))^[j] site) z := by
    rw [conditioned_iter d hr (site_controlled.translate z),translate_iter]; simp only [merge_zero]
  unfold combine
  simp_rw [E]
  exact conditioned_iter d hp (site_controlled.iter (kick_gauge d hr) j) i

def sequence (μ ν : Measure Pair) (f : Pair → ℝ) : Table :=
  fun i j => ((shift μ)^[i] ((shift ν)^[j] f)) 0

theorem actual_sequence (d : ℕ) (hp : PriorSurvival Q) (hr : PriorSurvival R) :
    actual d Q R = sequence (kick d Q) (kick d R) site := by
  funext i j
  unfold actual sequence
  split
  · exact combine_iter d hp hr i j
  rw [combine_iter d hr hp,iter_swap site_controlled (kick_gauge d hr) (kick_gauge d hp)]

def diff (μ ν : Measure Pair) (f : Pair → ℝ) (z : Pair) :=
  shift ν f z - shift μ f z

theorem Controlled.diff (hf : Controlled f) (hu : Integrable gauge μ) (hv : Integrable gauge ν) :
    Controlled (PoissonMix.diff μ ν f) := (hf.step hv).sub (hf.step hu)

theorem delta_sequence (hf : Controlled f) (hu : Integrable gauge μ)
    (hv : Integrable gauge ν) :
    delta (sequence μ ν f) = sequence μ ν (diff μ ν f) := by
  funext i j
  unfold delta sequence diff
  rw [iter_sub (hf.step hv) (hf.step hu) hv,
    iter_sub ((hf.step hv).iter hv j) ((hf.step hu).iter hv j) hu,
    iter_comm hf hv hu j, iterate_succ_apply,iterate_succ_apply]

def two (d : ℕ) (Q R : Law) :=
  diff (kick d Q) (kick d R) (diff (kick d Q) (kick d R) site)

theorem two_formula (d : ℕ) (hp : PriorSurvival Q) (hr : PriorSurvival R) :
    delta (delta (actual d Q R)) = sequence (kick d Q) (kick d R) (two d Q R) := by
  have h := kick_gauge d hp
  have j := kick_gauge d hr
  rw [actual_sequence d hp hr,delta_sequence site_controlled h j,
    delta_sequence (site_controlled.diff h j) h j]
  rfl

end Stationarity.PoissonMix
