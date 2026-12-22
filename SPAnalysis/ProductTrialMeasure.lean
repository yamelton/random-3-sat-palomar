module
public import SPAnalysis.DiscreteProducts
import all SPAnalysis.DiscreteProducts
public import SPAnalysis.Metric
import all SPAnalysis.Metric
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation
open scoped ENNReal
namespace SPA

private def Sites (a : RealAtoms) := ∀ z∈a, 0≤z.1 ∧ z.1<1 ∧ 0≤z.2
private theorem atom_sites (r : Trial) (hr : TrialLaw.Valid r) : Sites (exactAtoms r) := by
  intro z hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  exact ⟨by positivity,(div_lt_one (by exact_mod_cast hr.1)).mpr (by exact_mod_cast hr.2.2.2 b hb),by positivity⟩

private theorem product_sites {a : RealAtoms} (ha : Sites a) (n : ℕ) :
    ∀ z∈exactProducts a n,0≤z.1 ∧ z.1≤1 ∧ (0<n → z.1<1) ∧ 0≤z.2 := by
  induction a generalizing n with
  | nil =>
    by_cases h : n=0
    · subst n; simp [exactProducts]
    · simp [exactProducts,h]
  | cons x xs ih =>
    obtain ⟨p,w⟩ := x
    obtain ⟨p0,p1,w0⟩ := ha (p,w) (by simp)
    have old := ih (show Sites xs from fun z hz => ha z (by simp [hz]))
    intro z hz
    obtain ⟨i,ii,zi⟩ := List.mem_flatMap.mp hz
    obtain ⟨⟨q,v⟩,item,rfl⟩ := List.mem_map.mp zi
    obtain ⟨q0,q1,ql,v0⟩ := old (n-i) (q,v) item
    have pp := pow_nonneg p0 i
    have pu := pow_le_one₀ p0 p1.le (n:=i)
    refine ⟨mul_nonneg pp q0,(mul_le_one₀ pu q0 q1),?_,by dsimp only; positivity⟩
    intro np; by_cases ip : i=0
    · subst i; simpa using ql (by omega)
    · exact lt_of_le_of_lt (mul_le_of_le_one_right pp q1) (pow_lt_one₀ p0 p1 ip)

theorem original_atom_moment (r : Trial) (hr : TrialLaw.Valid r) (h : ℕ) :
    atomAverage (exactAtoms r) (·^h)=SurveyPropagation.moment (TrialLaw.law r hr) h := by
  rw [TrialLaw.moment_eq]
  change atomAverage (exactAtoms r) (·^h) = ((TrialLaw.rationalAverage r (·^h):ℚ):ℝ)
  unfold exactAtoms TrialLaw.rationalAverage atomAverage
  have distrib (l : List (ℕ × ℕ)) :
      (l.map (fun z => ((z.2:ℝ)/r.wden)*((z.1:ℝ)/r.xden)^h)).sum =
      ((l.map (fun z => (z.2:ℚ)*((z.1:ℚ)/r.xden)^h)).sum:ℝ)/r.wden := by
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons,List.sum_cons,ih,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
      ring
  simpa only [List.map_map,Function.comp_def,Rat.cast_div,Rat.cast_natCast] using distrib r.atoms

private def safeSite (v : ℝ) : Message := if h : v ∈ Ico (0:ℝ) 1 then ⟨v,h⟩ else ⟨0,by norm_num⟩
private def atomicMeasure : RealAtoms → Measure Message
  | [] => 0
  | z::zs => ENNReal.ofReal z.2 • Measure.dirac (safeSite z.1)+atomicMeasure zs

private theorem atomic_integrable (a : RealAtoms) (f : Message → ℝ) : Integrable f (atomicMeasure a) := by
  induction a with
  | nil => simp [atomicMeasure]
  | cons z a ih => exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private theorem atomic_integral (a : RealAtoms) (ha : Sites a) (f : ℝ → ℝ) :
    (∫ r : Message,f (r:ℝ) ∂(atomicMeasure a)) = atomAverage a f := by
  induction a with
  | nil => simp [atomicMeasure,atomAverage]
  | cons z a ih =>
    have ok := ha z (by simp)
    have hs : z.1 ∈ Ico (0:ℝ) 1 := ⟨ok.1,ok.2.1⟩
    rw [atomicMeasure,integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      (atomic_integrable a _),integral_smul_measure,integral_dirac]
    simp [atomAverage,ENNReal.toReal_ofReal ok.2.2,safeSite,hs,ih (fun p hp => ha p (by simp [hp]))]

/-- For any real test function the grouped trial atoms compute its exact
expectation under the actual product warning law. -/
theorem product_trial_expectation (r : Trial) (hr : TrialLaw.Valid r) (n : ℕ) (hn : 0<n) (f : ℝ → ℝ) :
    (∫ z : Message,f (z:ℝ) ∂(productLaw n hn (TrialLaw.law r hr):Measure Message)) =
    atomAverage (exactProducts (exactAtoms r) n) f := by
  let a := exactProducts (exactAtoms r) n
  have safe : Sites a := fun z hz => by
    obtain ⟨p0,_,p1,w⟩ := product_sites (atom_sites r hr) n z hz
    exact ⟨p0,p1 hn,w⟩
  let μ := atomicMeasure a
  have mass : μ.real univ=1 := by
    have h := atomic_integral a safe (fun v => v^0)
    dsimp only [a] at h
    rw [product_atom_moment,original_atom_moment r hr,SurveyPropagation.moment] at h
    simpa [μ,a] using h
  have finite : μ univ≠⊤ := by
    intro top; change (μ univ).toReal=1 at mass
    rw [top,ENNReal.toReal_top] at mass; norm_num at mass
  let prob : SurveyPropagation.Law := ⟨μ, ⟨by
    rw [←ENNReal.ofReal_toReal finite,←measureReal_def,mass]; simp⟩⟩
  have eqn : prob=productLaw n hn (TrialLaw.law r hr) := by
    apply law_eq_of_moments
    intro h
    change (∫ z : Message,(z:ℝ)^h ∂atomicMeasure a)=_
    rw [atomic_integral a safe (·^h),productLaw_moment,show a=exactProducts (exactAtoms r) n by rfl,product_atom_moment,original_atom_moment r hr]
  rw [←eqn]; exact atomic_integral a safe f

end SPA
