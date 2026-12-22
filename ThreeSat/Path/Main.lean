module
public import MeasurePort
public import ThreeSat.Path.Depth
import all ThreeSat.Path.Depth
@[expose] public section


/-!
Geometric decay of the expected path sums for both orientations. The
initial values can have any joint law with the correct marginals.
-/

open MeasureTheory Set Filter Topology ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

variable (P : Process)

def ratio := Real.sqrt (speed P)

theorem ratio_pos : 0 < ratio P := Real.sqrt_pos.mpr (speed_pos P)
theorem ratio_lt : ratio P < 1 := by
  have he : ratio P^2 < 1 := (Real.sq_sqrt (speed_pos P).le).trans_lt (speed_lt P)
  nlinarith only [he]
theorem ratio_sq : ratio P^2 = speed P := Real.sq_sqrt (speed_pos P).le

theorem half_power (d : ℕ) : speed P^(d/2) ≤ 2 * ratio P^d := by
  have he : speed P^(d/2) = ratio P^(2*(d/2)) := by rw [pow_mul,ratio_sq]
  have hr := pow_le_pow_of_le_one (ratio_pos P).le (ratio_lt P).le (show d ≤ 2*(d/2)+2 by omega)
  rw [pow_add,ratio_sq,← he] at hr
  have hi := pow_nonneg (speed_pos P).le (d/2)
  linarith only [hr,mul_le_mul_of_nonneg_left (speed_half P) hi]

def incoming : Bool → Measure Msg
  | true => P.data.ν
  | false => (P.data.ν.prod P.data.ν).map strength

instance incoming_prob (k : Bool) : IsProbabilityMeasure (incoming P k) := by
  cases k
  · exact Measure.isProbabilityMeasure_map strength_meas.aemeasurable
  · exact P.data.pν

def incomingAvg (k : Bool) := ∫ x, invGap x ∂incoming P k

theorem incoming_gap (k : Bool) :
    Mean (incoming P k) invGap (incomingAvg P k) ∧ incomingAvg P k ≤ 14/3 := by
  cases k
  · have hm := (gap_mean P).fst P.data.ν
    have he := mean_le (invGap_meas.comp strength_meas) (fun _ => (ip _).le) hm
      (fun z => mul_gap z.1 z.2)
    have hi := (integrable_map_measure invGap_meas.aestronglyMeasurable
      strength_meas.aemeasurable).mpr he.1
    refine ⟨Mean.of_int hi,?_⟩
    rw [incomingAvg,incoming,integral_map strength_meas.aemeasurable
      invGap_meas.aestronglyMeasurable]
    exact he.2.trans (gap_range P).2
  · exact ⟨gap_mean P,(gap_range P).2⟩

def Coupled (k : Bool) (ρ : Measure Couple) : Prop :=
  ρ.map Prod.fst = incoming P k ∧ ρ.map Prod.snd = incoming P k

def independent (k : Bool) := (incoming P k).prod (incoming P k)
theorem independent_ok (k : Bool) : Coupled P k (independent P k) :=
  ⟨measurePreserving_fst.map_eq,measurePreserving_snd.map_eq⟩

theorem envelope_mean {k : Bool} {ρ : Measure Couple} (h : Coupled P k ρ) :
    Mean ρ envelope (incomingAvg P k + incomingAvg P k) :=
  (mean_pull measurable_fst h.1 (incoming_gap P k).1).add
    (mean_pull measurable_snd h.2 (incoming_gap P k).1)

def PathsDecay : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (k : Bool) (d : ℕ) (ρ : Measure Couple), Coupled P k ρ →
    Integrable (paths P k d) ρ ∧ (∫ s, paths P k d s ∂ρ) ∈ Icc (0:ℝ) (K*ratio P^d)

theorem decay (hr : 63/10 ≤ (P.rate:ℝ)) : PathsDecay P := by
  obtain ⟨δ,hδ,hw⟩ := cutoff P hr
  have hs := factor_pos P hδ
  refine ⟨5600*(factor P δ + 2),by positivity,?_⟩
  intro k d ρ hρ
  have hd := depth P hδ hw k d
  have he := hd.average (envelope_mean P hρ)
  have hl := (incoming_gap P k).2
  refine ⟨he.1,integral_nonneg hd.nonneg,he.2.trans ?_⟩
  have hn := ratio_pos P
  calc
    _ ≤ (280*(factor P δ + 2)*speed P^(d/2))*10 :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) hd.pos
    _ ≤ (280*(factor P δ + 2)*(2*ratio P^d))*10 := by
      gcongr
      exact half_power P d
    _ = _ := by ring

theorem path_summable (hr : 63/10 ≤ (P.rate:ℝ)) {k : Bool}
    {ρ : Measure Couple} (hρ : Coupled P k ρ) :
    Summable fun d => ∫ s, paths P k d s ∂ρ := by
  obtain ⟨K,_,hK⟩ := decay P hr
  exact ((summable_geometric_of_lt_one (ratio_pos P).le (ratio_lt P)).mul_left K).of_nonneg_of_le
    (fun d => (hK k d ρ hρ).2.1) (fun d => (hK k d ρ hρ).2.2)

theorem path_vanish (hr : 63/10 ≤ (P.rate:ℝ)) (k : Bool) :
    Tendsto (fun d => ∫ s, paths P k d s ∂independent P k) atTop (𝓝 0) :=
  (path_summable P hr (independent_ok P k)).tendsto_atTop_zero

end ThreeSat.Path
