module
public import MeasurePort
public import ThreeSat.Info.Entropy
import all ThreeSat.Info.Entropy
public import ThreeSat.Path.Atom
import all ThreeSat.Path.Atom
@[expose] public section


/-!
A prior probability x in [0,1) and a refined probability X in [0,1].
We only need the conditional mean identity tested against monomials.
-/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Info

abbrev Posterior := Icc (0:ℝ) 1
abbrev Point := Msg × Posterior

def x (p : Point) := p.1.val
def X (p : Point) := p.2.val
def xGap (p : Point) := (1-x p)⁻¹
def mixed (n l : ℕ) (p : Point) := X p ^ n * x p ^ l
def uncertainty (p : Point) := ent (X p) * xGap p
def surprise (p : Point) := -log (1-x p)
def info (p : Point) := (1-X p)*log (1-X p)/(1-x p) - log (1-x p)

theorem xr (p : Point) : x p ∈ Ico (0:ℝ) 1 := p.1.property
theorem Xr (p : Point) : X p ∈ Icc (0:ℝ) 1 := p.2.property

@[fun_prop] theorem x_meas : Measurable x := by unfold x; fun_prop
@[fun_prop] theorem X_meas : Measurable X := by unfold X; fun_prop
@[fun_prop] theorem xGap_meas : Measurable xGap := by unfold xGap; fun_prop
@[fun_prop] theorem mixed_meas (n l : ℕ) : Measurable (mixed n l) := by unfold mixed; fun_prop
@[fun_prop] theorem unc_meas : Measurable uncertainty := by unfold uncertainty ent; fun_prop
@[fun_prop] theorem surprise_meas : Measurable surprise := by unfold surprise; fun_prop

theorem xp (p : Point) : 0 < 1-x p := sub_pos.mpr (xr p).2
theorem xg (p : Point) : 0 < xGap p := inv_pos.mpr (xp p)

theorem mixed_range (n l : ℕ) (p : Point) : mixed n l p ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (pow_nonneg (Xr p).1 _) (pow_nonneg (xr p).1 _),
    mul_le_one₀ (pow_le_one₀ (Xr p).1 (Xr p).2)
      (pow_nonneg (xr p).1 _) (pow_le_one₀ (xr p).1 (xr p).2.le)⟩

theorem unc_range (p : Point) : uncertainty p ∈ Icc (0:ℝ) (xGap p) :=
  ⟨mul_nonneg (ent_bounds (Xr p)).1 (xg p).le,
    mul_le_of_le_one_left (xg p).le (ent_bounds (Xr p)).2⟩

theorem surprise_range (p : Point) : surprise p ∈ Icc (0:ℝ) (xGap p) := by
  refine ⟨neg_nonneg.mpr (Real.log_nonpos (xp p).le (sub_le_self _ (xr p).1)),?_⟩
  rw [surprise,← log_inv]
  exact (Real.log_le_sub_one_of_pos (xg p)).trans (sub_le_self _ zero_le_one)

theorem info_eq (p : Point) : info p = surprise p - uncertainty p := by
  unfold info surprise uncertainty ent xGap
  ring

structure Experiment where
  law : Measure Point
  [prob : IsProbabilityMeasure law]
  finite : Integrable xGap law

attribute [instance] Experiment.prob

namespace Experiment
variable (E : Experiment)

def prior := E.law.map Prod.fst

instance prob_prior : IsProbabilityMeasure E.prior :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

def c (n l : ℕ) := ∫ p, mixed n l p ∂E.law
def b (l : ℕ) := moment E.prior l
def loss := ∫ p, uncertainty p ∂E.law
def base := ∫ p, surprise p ∂E.law
def gain := ∫ p, info p ∂E.law

def Calibrated : Prop := ∀ l, E.c 1 l = E.b (l+1)
def Martingale : Prop :=
  ∀ f : Msg → ℝ, Measurable f → (∀ t, f t ∈ Icc (0:ℝ) 1) →
    (∫ p, X p * f p.1 ∂E.law) = ∫ p, x p * f p.1 ∂E.law

theorem c_mean (n l : ℕ) : Mean E.law (mixed n l) (E.c n l) :=
  Mean.of_int (bounded' (mixed_meas n l) (mixed_range _ _))

theorem c_range (n l : ℕ) : E.c n l ∈ Icc (0:ℝ) 1 := mean_range (mixed_meas n l) (mixed_range _ _)

theorem b_mean (l : ℕ) : Mean E.law (fun p => x p ^ l) (E.b l) :=
  mean_pull measurable_fst (show E.law.map Prod.fst = E.prior from rfl)
    (Mean.of_int (int_message E.prior l))

theorem c_zero (l : ℕ) : E.c 0 l = E.b l := by
  simpa only [c,mixed,pow_zero,one_mul] using (E.b_mean l).eq

theorem martingale_calibrated (h : E.Martingale) : E.Calibrated := by
  intro l
  have he := h (fun t => t.val ^ l) (by fun_prop)
    (fun t => ⟨pow_nonneg t.2.1 _,pow_le_one₀ t.2.1 t.2.2.le⟩)
  rw [← (E.b_mean (l+1)).eq,c]
  simp only [mixed,pow_succ',pow_zero,mul_one]
  exact he

theorem loss_mean : Mean E.law uncertainty E.loss := Mean.of_int
  (E.finite.mono' unc_meas.aestronglyMeasurable (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (unc_range p).1]; exact (unc_range p).2))

theorem base_mean : Mean E.law surprise E.base := Mean.of_int
  (E.finite.mono' surprise_meas.aestronglyMeasurable (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (surprise_range p).1]; exact (surprise_range p).2))

theorem gain_mean : Mean E.law info (E.base-E.loss) :=
  (E.base_mean.sub E.loss_mean).congr (fun p => (info_eq p).symm)

theorem gain_eq : E.gain = E.base-E.loss := E.gain_mean.eq
theorem loss_pos : 0 ≤ E.loss := E.loss_mean.nonneg (fun p => (unc_range p).1)

end Experiment
end ThreeSat.Info
