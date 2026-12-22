module
public import ThreeSat.Hardy.Open
import all ThreeSat.Hardy.Open
@[expose] public section


/-! Bounded analytic functions of two sign fields. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Hardy

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section


open ThreeSat.Reference

variable {μ : Measure Factor} [IsProbabilityMeasure μ] {Q : Rule}
  {e M N : ℝ} {f g : ℝ → ℝ}

theorem OpenTest.add (h : OpenTest f M) (k : OpenTest g N) :
    OpenTest (fun x => f x + g x) (M+N) := by
  obtain ⟨F,hd,hb,he⟩ := h.ext
  obtain ⟨G,td,tb,te⟩ := k.ext
  exact ⟨add_pos h.pos k.pos,fun z => F z+G z,hd.add td,
    fun z hz => (norm_add_le _ _).trans (add_le_add (hb z hz) (tb z hz)),
    fun x hx => by dsimp only; rw [he x hx,te x hx,Complex.ofReal_add]⟩

theorem OpenTest.scale (h : OpenTest f M) {a : ℝ} (ha : 0 < a) :
    OpenTest (fun x => a*f x) (a*M) := by
  obtain ⟨F,hd,hb,he⟩ := h.ext
  refine ⟨mul_pos ha h.pos,fun z => (a:ℂ)*F z,(differentiableOn_const _).mul hd,
    fun z hz => ?_,fun x hx => by dsimp only; rw [he x hx,Complex.ofReal_mul]⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (hb _ hz) ha.le

theorem OpenTest.mono (h : OpenTest f M) (hm : M ≤ N) : OpenTest f N := by
  obtain ⟨F,hd,hb,he⟩ := h.ext
  exact ⟨h.pos.trans_le hm,F,hd,fun z hz => (hb z hz).trans hm,he⟩

theorem OpenTest.congr (h : OpenTest f M) (hs : ∀ x ∈ Ioc (0:ℝ) 1, f x = g x) :
    OpenTest g M := by
  obtain ⟨F,hd,hb,he⟩ := h.ext
  exact ⟨h.pos,F,hd,hb,fun x hx => by rw [he x hx,hs x hx]⟩

theorem two (h : Good Q) (hc : Reference.Accurate μ Q e)
    {f : ℝ → ℝ → ℝ}
    (hi : Integrable (fun z : Pair => f z.1 z.2) (μ.prod μ))
    (hl : ∀ y ∈ Ioc (0:ℝ) 1, OpenTest (fun x => f x y) M)
    (hr : ∀ x ∈ Ioc (0:ℝ) 1, OpenTest (f x) M) :
    |(∫ z : Pair, f z.1 z.2 ∂μ.prod μ) - twice Q f| ≤ e*M + e*M := by
  let G (x : ℝ) := ∫ y : Factor, f x y ∂μ
  have hg : Mean μ (fun y => average den Q (fun x => f x y)) (average den Q G) := by
    refine average_mean (f:=fun x (y : Factor) => f x y) (fun p hq => ?_)
    have ha := hr _ (h.loc hq)
    exact Mean.of_int (bounded ha.meas (fun y => ha.bound y.2))
  have ha := Mean.of_int hi.integral_prod_right
  have hh := ha.sub hg
  rw [integral_prod_symm _ hi]
  refine (abs_sub_le _ (average den Q G) _).trans (add_le_add ?_ ?_)
  · rw [← hh.eq,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (C:=e*M) (ae_of_all _ fun y => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact estimate (hl _ y.2) h hc
  · exact average_close h fun _ hq => estimate (hr _ (h.loc hq)) h hc

end
end ThreeSat.Hardy
