module
public import MeasurePort
public import ThreeSat.Limits.Fields
import all ThreeSat.Limits.Fields
@[expose] public section


/-! Generating functions for two independent sign classes in the
Poisson limit. No assumption on the dependence of a mark on a survey. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Limits

variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
   {P : ℕ → Law Ω} {μ : Measure Ω}

open Survey Tree Stability

def split (s : Finset ℕ) (a : Board) (d : Bool) (x y : ℝ) :=
  ∏ i ∈ s, if a.sign i = d then x else y

def typical (F : Frame) (x y : ℝ) :=
  (F.vertex true).E fun a => split a.ports a true x y
def pointed (F : Frame) (x y : ℝ) :=
  (F.tip true).E fun v => split v.rest v.board (same v) x y

def signLimit (r : ℝ) (x y : ℝ) := exp (r*(x-1))*exp (r*(y-1))

def Poisson (G : ℕ → ℝ → ℝ → ℝ) (r : ℝ) :=
  ∀ {u v : ℕ → ℝ} {a b : ℝ}, (∀ n, Valid (u n)) → (∀ n, Valid (v n)) →
    Tendsto u atTop (𝓝 a) → Tendsto v atTop (𝓝 b) →
    Tendsto (fun n => G n (u n) (v n)) atTop (𝓝 (signLimit r a b))

structure Standard (S : ℕ → Scheme) (T : Process) : Prop where
  pool : ∀ i : ℕ, Tendsto (fun n => ((S n).pool true).E (fun p => p.val^i))
    atTop (𝓝 (moment T.data.ν i))
  sites : Poisson (fun n => typical (S n).toFrame) T.rate
  sockets : Poisson (fun n => pointed (S n).toFrame) T.rate

omit [MeasurableSpace Ω] in
theorem independent [Inhabited Ω] (s : Finset ℕ) (a : Board) (d : Bool) (P : Law Ω)
    (f g : Ω → ℝ) :
    (Network.iid s P).E (fun t =>
      ∏ i ∈ s, if a.sign i = d then f (t i) else g (t i)) =
    split s a d (P.E f) (P.E g) := by
  rw [Network.iid,Law.batch_prod _ _ (fun i x => if a.sign i = d then f x else g x)]
  apply prod_congr rfl
  intro i _
  by_cases h : a.sign i = d <;> simp only [h,if_true,if_false]

theorem column {v : Focus} (hv : Ready false v) : v.rest.card = 2 := by
  rw [Focus.rest,card_erase_of_mem hv.fits,Board.ports,card_range,hv.good rfl]

theorem sign_power (T : Process) (i : ℕ) :
    Mean T.data.μ (fun a => a.val^i)
      (exp ((T.rate:ℝ)*((∫ z, (1-z.val)^i ∂(T.data.ν.prod T.data.ν).map strength)-1))) := by
  haveI : IsProbabilityMeasure ((T.data.ν.prod T.data.ν).map strength) :=
    Measure.isProbabilityMeasure_map strength_meas.aemeasurable
  rw [← T.signs]
  refine Info.compound_mean (Mean.of_int (int_pow (by fun_prop)
    (fun z => complement (rate_valid z)) i)) _ sign_meas (by fun_prop)
    (fun a => pow_nonneg a.2.1.le _) ?_
  intro n x
  simp only [signOutput,prod_pow]

namespace Standard
variable {S : ℕ → Scheme} {T : Process} {r B τ : ℝ} (h : Standard S T)
include h

theorem estimate (hb : Family S r B τ) (i : ℕ) :
    Tendsto (fun n => ((S n).history true n).E (fun x => ((S n).estimate true n x).val^i))
      atTop (𝓝 (moment T.data.ν i)) := by
  refine near (h.pool i) ((hb.deviations true).scale i) fun n => ?_
  let F := S n
  rw [← F.latent_pool true n,Law.E_bind,← Law.E_sub,Scheme.deviation,← Law.E_scale]
  refine (Law.E_abs _ _).trans (Law.E_mono _ fun x => ?_)
  rw [← (F.latent true n x).E_const ((F.estimate true n x).val^i),← Law.E_sub,← Law.E_scale]
  refine (Law.E_abs _ _).trans (Law.E_mono _ fun p => ?_)
  rw [abs_sub_comm]
  exact pow_lip (rate_valid _) (rate_valid _) _

end Standard
end ThreeSat.Limits
