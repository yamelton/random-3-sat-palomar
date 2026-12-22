module
public import SPAnalysis.Common
import all SPAnalysis.Common
public import SPAnalysis.Statement
import all SPAnalysis.Statement
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SurveyPropagation.TrialLaw

def Valid (r : SPA.Trial) : Prop :=
  0 < r.xden ∧ 0 < r.wden ∧ (r.atoms.map Prod.snd).sum = r.wden ∧
    ∀ a ∈ r.atoms, a.1 < r.xden

private def site (s d : ℕ) : Message :=
  if h : s < d then ⟨s/d,by positivity,(div_lt_one (by exact_mod_cast (show 0 < d by omega))).mpr
    (by exact_mod_cast h)⟩ else ⟨0,by norm_num⟩

private def rawMeasure (sd : ℕ) : List (ℕ × ℕ) → Measure Message
  | [] => 0
  | (s,w) :: rest => (w : ℝ≥0∞) • Measure.dirac (site s sd) + rawMeasure sd rest

private theorem raw_univ (sd : ℕ) (l : List (ℕ × ℕ)) :
    rawMeasure sd l univ = ((l.map Prod.snd).sum : ℕ) := by
  induction l with
  | nil => simp [rawMeasure]
  | cons a l ih => rcases a with ⟨s,w⟩; simp [rawMeasure,ih]

def law (r : SPA.Trial) (hr : Valid r) : Law :=
  ⟨(r.wden : ℝ≥0∞)⁻¹ • rawMeasure r.xden r.atoms,⟨by
    simp only [Measure.smul_apply,smul_eq_mul,raw_univ,hr.2.2.1]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hr.2.1.ne') (by simp)⟩⟩

private theorem integrable_raw (sd : ℕ) (l : List (ℕ × ℕ)) (f : Message → ℝ) :
    Integrable f (rawMeasure sd l) := by
  induction l with
  | nil => simp [rawMeasure]
  | cons a l ih =>
    rcases a with ⟨s,w⟩
    exact ((integrable_dirac (by simp)).smul_measure (by simp : (w:ℝ≥0∞) ≠ ⊤)).add_measure ih

private theorem integral_raw (sd : ℕ) (l : List (ℕ × ℕ)) (f : Message → ℝ) :
    (∫ u, f u ∂(rawMeasure sd l)) = (l.map fun a => (a.2 : ℝ) * f (site a.1 sd)).sum := by
  induction l with
  | nil => simp [rawMeasure]
  | cons a l ih =>
    rcases a with ⟨s,w⟩
    rw [rawMeasure,integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp)) (integrable_raw _ _ _)]
    simp [integral_smul_measure,ih]

def rationalAverage (r : SPA.Trial) (f : ℚ → ℚ) : ℚ :=
  @List.sum ℚ Rat.instAdd ⟨Rat.ofInt (Int.ofNat 0)⟩
    (r.atoms.map fun a => (a.2 : ℚ)*f (a.1/r.xden)) / r.wden

theorem integral_eq_rational (r : SPA.Trial) (hr : Valid r) (f : Message → ℝ) (g : ℚ → ℚ)
    (fits : ∀ a ∈ r.atoms, f (site a.1 r.xden) = (g ((a.1:ℚ)/r.xden) : ℚ)) :
    (∫ u, f u ∂(law r hr : Measure Message)) = rationalAverage r g := by
  change (∫ u, f u ∂((r.wden : ℝ≥0∞)⁻¹ • rawMeasure r.xden r.atoms)) = _
  rw [integral_smul_measure,integral_raw]
  have cast_sum (l : List (ℕ × ℕ)) (hs : ∀ a ∈ l, f (site a.1 r.xden) = (g ((a.1:ℚ)/r.xden) : ℚ)) :
      (l.map (fun a => (a.2 : ℝ)*f (site a.1 r.xden))).sum =
      (((l.map (fun a => (a.2 : ℚ)*g (a.1/r.xden))).sum : ℚ) : ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
      rw [hs a (by simp),ih (fun b hb => hs b (by simp [hb]))]
  rw [cast_sum r.atoms fits]
  simp [rationalAverage,div_eq_inv_mul]

def rationalMoment (r : SPA.Trial) (h : ℕ) := rationalAverage r (·^h)
def rationalInverse (r : SPA.Trial) := rationalAverage r (fun u => (1-u)⁻¹)

theorem moment_eq (r : SPA.Trial) (hr : Valid r) (h : ℕ) :
    moment (law r hr) h = (rationalMoment r h : ℚ) := by
  apply integral_eq_rational
  intro a ha
  simp [site,hr.2.2.2 a ha]

theorem inverse_eq (r : SPA.Trial) (hr : Valid r) :
    inverseMoment (law r hr) = (rationalInverse r : ℚ) := by
  apply integral_eq_rational
  intro a ha
  simp [site,hr.2.2.2 a ha]

theorem finite (r : SPA.Trial) (hr : Valid r) : finiteInverse (law r hr) :=
  (integrable_raw _ _ _).smul_measure (by simp [Nat.ne_of_gt hr.2.1])

theorem valid_printed (r : SPA.Trial) (hr : r ∈ SPA.trials) : Valid r := by
  simp only [SPA.trials,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h <;> subst r <;> unfold Valid <;> decide

private def rp (k : ℕ) : ℚ := (1/2:ℚ)^k
private def repsilon (k : ℕ) : ℚ := (121/100:ℚ)*k*rp k
private def rb (k h : ℕ) : ℚ := (1/2:ℚ)^h + repsilon k*(1/2-(1/2:ℚ)^h)

private theorem cast_rp (k : ℕ) : ((rp k : ℚ):ℝ) = Common.p k := by
  simp [rp,Common.p]
private theorem cast_repsilon (k : ℕ) : ((repsilon k : ℚ):ℝ) = Common.epsilon k := by
  simp [repsilon,Common.epsilon,cast_rp]
private theorem cast_rb (k h : ℕ) : ((rb k h : ℚ):ℝ) = Common.b k h := by
  simp [rb,Common.b,cast_repsilon]

private def commonTests (r : SPA.Trial) : Prop :=
  (1-rp r.k)/2 ≤ rationalMoment r 1 ∧
  (∀ h : Fin 8, rationalMoment r (h.val+1) ≤ rb r.k (h.val+1)) ∧
  rationalMoment r 8 ≤ repsilon r.k/2 ∧ repsilon r.k ≤ 1 ∧ rationalInverse r ≤ 11/4

private instance (r : SPA.Trial) : Decidable (commonTests r) := by unfold commonTests; infer_instance

private theorem common_rows (r : SPA.Trial) (hr : r ∈ SPA.trials) (hk : 5 ≤ r.k) :
    commonTests r := by
  simp only [SPA.trials,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h <;> subst r
  · norm_num [SPA.row3] at hk
  · norm_num [SPA.row4] at hk
  all_goals decide +kernel

/-- All six rational laws printed for k = 5,...,10 belong to the real
common class. Eight exact moment comparisons suffice for each full profile. -/
theorem printed_common_mem (r : SPA.Trial) (hr : r ∈ SPA.trials) (hk : 5 ≤ r.k) :
    Common.inClass r.k (law r (valid_printed r hr)) := by
  obtain ⟨mean,head,tail,eps,inv⟩ := common_rows r hr hk
  have valid := valid_printed r hr
  refine ⟨?_,?_,finite r valid,?_⟩
  · rw [moment_eq,←cast_rp]
    exact_mod_cast mean
  · intro h hh
    by_cases small : h ≤ 8
    · let i : Fin 8 := ⟨h-1,by omega⟩
      have he := head i
      rw [show i.val+1=h by dsimp [i]; omega] at he
      rw [moment_eq,←cast_rb]
      exact_mod_cast he
    · have ht := moment_antitone (law r valid) (show 8 ≤ h by omega)
      rw [moment_eq r valid 8] at ht
      have ht' : (rationalMoment r 8 : ℝ) ≤ Common.epsilon r.k/2 := by
        rw [←cast_repsilon]; exact_mod_cast tail
      have heps : Common.epsilon r.k ≤ 1 := by rw [←cast_repsilon]; exact_mod_cast eps
      refine (ht.trans ht').trans ?_
      unfold Common.b
      nlinarith [mul_nonneg (sub_nonneg.mpr heps) (show 0 ≤ (1/2:ℝ)^h by positivity)]
  · rw [inverse_eq]
    convert (Rat.cast_le (K := ℝ)).mpr inv using 1; norm_num

end SurveyPropagation.TrialLaw
