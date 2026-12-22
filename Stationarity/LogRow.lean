module
public import Stationarity.LogSeries
import all Stationarity.LogSeries
public import Stationarity.Bootstrap
import all Stationarity.Bootstrap
@[expose] public section


/-!
# Opposite-row insertion

Expand the log cost and the reciprocal of the prior normalizer jointly.
The four nonnegative series are integrated separately. Removing the
order-one row uses calibration, and the shifted rows give the signed
coefficient in the logarithmic bootstrap.
-/
open Set MeasureTheory Filter
noncomputable section
namespace Stationarity
open LogBound

structure LogRowData (ρ : ProbabilityMeasure UnitI) (Q : Law) (r e : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  x : Ω → ℝ
  p : Ω → ℝ
  y : Ω → ℝ
  mx : Measurable x
  mp : Measurable p
  my : Measurable y
  range : ∀ᵐ w ∂μ, x w ∈ Ico 0 1 ∧ p w ∈ Ico 0 1 ∧ y w ∈ Ico 0 1
  factor : ∀ j n l : ℕ, (∫ w, x w^j * p w^l * y w^n ∂μ) =
    priorPower Q j * (mixedMoment Q n l)^2
  prior : ∀ j l : ℕ, (∫ w, x w^j * p w^l ∂μ) = priorPower Q j * (priorPower Q l)^2
  integrable : Integrable (fun w => (logCost (y w) + logCost (p w)) * (1-x w*p w)⁻¹) μ
  insert : e = (3*r/2) * (∫ w, ((1 - x w * y w)/(1 - x w * p w)) *
    logCost (y w) - logCost (p w) ∂μ)

attribute [instance] LogRowData.space LogRowData.prob

private theorem dropZeroRow {F : Index → ℝ} {a : ℝ} (h : HasSum F a)
    (h0 : ∀ l, F (0,l) = 0) : HasSum (fun i : Index => F (i.1+1,i.2)) a := by
  let G (i : Index) := (i.1+1,i.2)
  have ginj : Function.Injective G := by
    rintro ⟨m,l⟩ ⟨n,k⟩ hmn
    simpa [G] using hmn
  have hs := h.summable.comp_injective ginj
  have hh : HasSum (fun m => ∑' l, F (m,l)) a :=
    h.prod_fiberwise (fun m => (h.summable.prod_factor m).hasSum)
  have hr := (hasSum_nat_add_iff' 1).2 hh
  simp only [Finset.sum_range_one,h0,tsum_zero,sub_zero] at hr
  rw [← hr.tsum_eq]
  change HasSum (F ∘ G) (∑' m, ∑' l, (F ∘ G) (m,l))
  rw [← hs.tsum_prod]
  exact hs.hasSum

private def term (x p t a : ℝ) (i : Index) : ℝ :=
  a * (t^(i.1+1)/((i.1:ℝ)+1) * (x*p)^i.2)

private theorem term_sum {x p t : ℝ} (hx : x ∈ Ico 0 1) (hp : p ∈ Ico 0 1)
    (ht : t ∈ Ico 0 1) (a : ℝ) :
    HasSum (term x p t a) (a * (logCost t * (1-x*p)⁻¹)) := by
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg ht.1).trans_lt ht.2)
  have h2 := hasSum_geometric_of_lt_one (mul_nonneg hx.1 hp.1)
    ((mul_le_of_le_one_right hx.1 hp.2.le).trans_lt hx.2)
  have hm := h1.summable.mul_of_nonneg h2.summable
    (fun m => div_nonneg (pow_nonneg ht.1 _) (by positivity))
    (fun l => pow_nonneg (mul_nonneg hx.1 hp.1) _)
  simpa only [term,logCost] using! (h1.mul h2 hm).mul_left a

namespace LogRowData
variable {ρ : ProbabilityMeasure UnitI} {Q : Law} {r e : ℝ}
variable (D : LogRowData ρ Q r e)

private def total (t a : D.Ω → ℝ) (w : D.Ω) :=
  a w * (logCost (t w) * (1 - D.x w * D.p w)⁻¹)

private theorem component {t a : D.Ω → ℝ} (mt : Measurable t) (ma : Measurable a)
    (h : ∀ᵐ w ∂D.μ, t w ∈ Ico 0 1 ∧ a w ∈ Icc 0 1 ∧ (t w = D.y w ∨ t w = D.p w)) :
    Integrable (D.total t a) D.μ ∧
    HasSum (fun i => ∫ w, term (D.x w) (D.p w) (t w) (a w) i ∂D.μ)
      (∫ w, D.total t a w ∂D.μ) := by
  let F (i : Index) (w : D.Ω) := term (D.x w) (D.p w) (t w) (a w) i
  have ht : ∀ᵐ w ∂D.μ, HasSum (fun i => F i w) (D.total t a w) := by
    filter_upwards [h,D.range] with w hw hr
    exact term_sum hr.1 hr.2.1 hw.1 _
  have hn {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : 0 ≤ logCost v :=
    neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hv.2.le) (sub_le_self 1 hv.1))
  have hi : Integrable (D.total t a) D.μ := by
    have hm : Measurable (D.total t a) :=
      ma.mul (((measurable_const.sub mt).log.neg).mul (measurable_const.sub (D.mx.mul D.mp)).inv)
    apply D.integrable.mono' hm.aestronglyMeasurable
    filter_upwards [h,D.range] with w hw hr
    have hh := (mul_le_of_le_one_right hr.1.1 hr.2.1.2.le).trans_lt hr.1.2
    have hpos := (inv_pos.mpr (sub_pos.mpr hh)).le
    have he : logCost (t w) ≤ logCost (D.y w) + logCost (D.p w) := by
      rcases hw.2.2 with he|he
      · rw [he]; exact le_add_of_nonneg_right (hn hr.2.1)
      · rw [he]; exact le_add_of_nonneg_left (hn hr.2.2)
    unfold total
    rw [Real.norm_of_nonneg (mul_nonneg hw.2.1.1 (mul_nonneg (hn hw.1) hpos))]
    exact (mul_le_of_le_one_left (mul_nonneg (hn hw.1) hpos) hw.2.1.2).trans
      (mul_le_mul_of_nonneg_right he hpos)
  refine ⟨hi,hasSum_integral_of_dominated_convergence (F := F) F ?_ ?_ ?_ ?_ ht⟩
  · intro i
    exact (ma.mul (((mt.pow_const _).div_const _).mul ((D.mx.mul D.mp).pow_const _))).aestronglyMeasurable
  · intro i
    filter_upwards [h,D.range] with w hw hr
    exact (Real.norm_of_nonneg (mul_nonneg hw.2.1.1 (mul_nonneg
      (div_nonneg (pow_nonneg hw.1.1 _) (by positivity))
      (pow_nonneg (mul_nonneg hr.1.1 hr.2.1.1) _)))).le
  · exact ht.mono (fun _ hw => hw.summable)
  · exact hi.congr (ht.mono fun _ hw => hw.tsum_eq.symm)

private def base (Q : Law) (n l : ℕ) :=
  mixedMoment Q n l ^ 2 - priorPower Q (n+l) ^ 2

private theorem positive :
    HasSum (fun i : Index => priorPower Q i.2 * base Q (i.1+1) i.2 / ((i.1:ℝ)+1))
      ((∫ w, D.total D.y 1 w ∂D.μ) - (∫ w, D.total D.p 1 w ∂D.μ)) := by
  have hy := D.component (a := 1) D.my measurable_const
    (D.range.mono fun _ h => ⟨h.2.2,⟨zero_le_one, le_rfl⟩, Or.inl rfl⟩)
  have hp := D.component (a := 1) D.mp measurable_const
    (D.range.mono fun _ h => ⟨h.2.1,⟨zero_le_one, le_rfl⟩, Or.inr rfl⟩)
  apply (hy.2.sub hp.2).congr_fun
  intro i
  have ey (w : D.Ω) : term (D.x w) (D.p w) (D.y w) 1 i =
      (D.x w^i.2 * D.p w^i.2 * D.y w^(i.1+1)) / ((i.1:ℝ)+1) := by
    unfold term; rw [mul_pow]; ring
  have ep (w : D.Ω) : term (D.x w) (D.p w) (D.p w) 1 i =
      (D.x w^i.2 * D.p w^(i.1+1+i.2)) / ((i.1:ℝ)+1) := by
    unfold term; rw [mul_pow,pow_add]; ring
  simp only [Pi.one_apply,ey,ep,integral_div,D.factor,D.prior,base]
  ring

private theorem negative :
    HasSum (fun i : Index => priorPower Q (i.2+1) * base Q (i.1+2) i.2 / ((i.1:ℝ)+1))
      ((∫ w, D.total D.y (D.x * D.y) w ∂D.μ) - (∫ w, D.total D.p (D.x * D.p) w ∂D.μ)) := by
  have hy := D.component (a := D.x * D.y) D.my (D.mx.mul D.my)
    (D.range.mono fun _ h => ⟨h.2.2,⟨mul_nonneg h.1.1 h.2.2.1,
      (mul_le_of_le_one_right h.1.1 h.2.2.2.le).trans h.1.2.le⟩, Or.inl rfl⟩)
  have hp := D.component (a := D.x * D.p) D.mp (D.mx.mul D.mp)
    (D.range.mono fun _ h => ⟨h.2.1,⟨mul_nonneg h.1.1 h.2.1.1,
      (mul_le_of_le_one_right h.1.1 h.2.1.2.le).trans h.1.2.le⟩, Or.inr rfl⟩)
  apply (hy.2.sub hp.2).congr_fun
  intro i
  have ey (w : D.Ω) : term (D.x w) (D.p w) (D.y w) (D.x w * D.y w) i =
      (D.x w^(i.2+1) * D.p w^i.2 * D.y w^(i.1+2)) / ((i.1:ℝ)+1) := by
    unfold term; rw [mul_pow]; ring
  have ep (w : D.Ω) : term (D.x w) (D.p w) (D.p w) (D.x w * D.p w) i =
      (D.x w^(i.2+1) * D.p w^(i.1+2+i.2)) / ((i.1:ℝ)+1) := by
    unfold term; simp only [mul_pow,pow_add]; ring
  simp only [Pi.mul_apply,ey,ep,integral_div,D.factor,D.prior,base]
  ring

private theorem cost_identity :
    e = 3*r/2 * (((∫ w, D.total D.y 1 w ∂D.μ) - (∫ w, D.total D.p 1 w ∂D.μ)) -
      ((∫ w, D.total D.y (D.x * D.y) w ∂D.μ) - (∫ w, D.total D.p (D.x * D.p) w ∂D.μ))) := by
  have y := (D.component (a := 1) D.my measurable_const
    (D.range.mono fun _ h => ⟨h.2.2,⟨zero_le_one, le_rfl⟩, Or.inl rfl⟩)).1
  have p := (D.component (a := 1) D.mp measurable_const
    (D.range.mono fun _ h => ⟨h.2.1,⟨zero_le_one, le_rfl⟩, Or.inr rfl⟩)).1
  have xy := (D.component (a := D.x * D.y) D.my (D.mx.mul D.my)
    (D.range.mono fun _ h => ⟨h.2.2,⟨mul_nonneg h.1.1 h.2.2.1,
      (mul_le_of_le_one_right h.1.1 h.2.2.2.le).trans h.1.2.le⟩, Or.inl rfl⟩)).1
  have xp := (D.component (a := D.x * D.p) D.mp (D.mx.mul D.mp)
    (D.range.mono fun _ h => ⟨h.2.1,⟨mul_nonneg h.1.1 h.2.1.1,
      (mul_le_of_le_one_right h.1.1 h.2.1.2.le).trans h.1.2.le⟩, Or.inr rfl⟩)).1
  refine D.insert.trans ?_
  congr 1
  have hA : Integrable (fun w => D.total D.y 1 w - D.total D.p 1 w) D.μ := y.sub p
  have hB : Integrable (fun w =>
    D.total D.y (D.x*D.y) w - D.total D.p (D.x*D.p) w) D.μ := xy.sub xp
  rw [← integral_sub y p, ← integral_sub xy xp, ← integral_sub hA hB]
  apply integral_congr_ae
  filter_upwards [D.range] with w hw
  have h0 := (sub_pos.mpr ((mul_le_of_le_one_right hw.1.1 hw.2.1.2.le).trans_lt hw.1.2)).ne'
  simp only [total,Pi.mul_apply,Pi.one_apply]
  field_simp
  ring

theorem hasSum (D : LogRowData ρ Q r e) (hQ : Q ∈ admissible ρ) :
    HasSum (correction r (moment (silent ρ)) (moment Q) (priorPower Q)) e := by
  have h0 (l : ℕ) : priorPower Q l * base Q 1 l / (((0:ℕ):ℝ)+1) = 0 := by
    simp only [base,hQ.2 l,priorPower,add_comm 1 l,sub_self,mul_zero,zero_div]
  have hs := dropZeroRow D.positive h0
  rw [D.cost_identity]
  apply ((hs.sub D.negative).mul_left (3*r/2)).congr_fun
  intro i
  have he : base Q (i.1+2) i.2 = changes (moment (silent ρ)) (moment Q) i := by
    rw [changes,silent_prior hQ]; rfl
  change _ = 3*r/2*(priorPower Q i.2 * base Q (i.1+2) i.2 /
      (((i.1+1:ℕ):ℝ)+1) - priorPower Q (i.2+1) * base Q (i.1+2) i.2 / ((i.1:ℝ)+1))
  rw [he,Nat.cast_add,Nat.cast_one,show (i.1:ℝ)+1+1 = i.1+2 by ring]
  unfold correction drift momentWeight
  field_simp

end LogRowData
end Stationarity
