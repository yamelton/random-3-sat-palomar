module
public import ThreeSat.Path.Growth
import all ThreeSat.Path.Growth
@[expose] public section


open MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

def raiseMsg (p : Pair) (x : Msg) : Msg := ⟨inc (U p) (W p) x,(legal p).inc_range x.property⟩
def lowerMsg (p : Pair) (x : Msg) : Msg := ⟨dec (U p) x,(legal p).dec_range x.property⟩
def raise (p : Pair) (s : Couple) := (raiseMsg p s.1,raiseMsg p s.2)
def lower (p : Pair) (s : Couple) := (lowerMsg p s.1,lowerMsg p s.2)

@[fun_prop] theorem raise_meas : Measurable (fun z : Pair × Couple => raise z.1 z.2) := by
  unfold raise raiseMsg inc free
  apply Measurable.prodMk <;> apply Measurable.subtype_mk <;> fun_prop
@[fun_prop] theorem lower_meas : Measurable (fun z : Pair × Couple => lower z.1 z.2) := by
  unfold lower lowerMsg dec
  apply Measurable.prodMk <;> apply Measurable.subtype_mk <;> fun_prop

theorem raise_gap (p : Pair) (x : Msg) :
    invGap (raiseMsg p x) ≤ invGap x * invGap (message p) := by
  change (1-inc (U p) (W p) x)⁻¹ ≤ (1-x.val)⁻¹*(1-U p)⁻¹
  rw [(legal p).one_inc x.property,← mul_inv,mul_comm (1-x.val)]
  apply inv_anti₀ (mul_pos (legal p).u_gap (sub_pos.mpr x.2.2))
  exact le_div_self (mul_nonneg (legal p).u_gap.le (sub_nonneg.mpr x.2.2.le))
    ((legal p).swap.denom x.property) (sub_le_self _ (mul_nonneg (legal p).right x.2.1))

theorem lower_gap (p : Pair) (x : Msg) :
    invGap (lowerMsg p x) ≤ invGap x * invGap (message p) := by
  apply le_trans _ (le_mul_of_one_le_left (ip (message p)).le (il x))
  change (1-dec (U p) x)⁻¹ ≤ (1-U p)⁻¹
  rw [(legal p).one_dec x.property]
  exact inv_anti₀ (legal p).u_gap (le_div_self (legal p).u_gap.le
    ((legal p).denom x.property) (sub_le_self _ (mul_nonneg (legal p).left x.2.1)))

theorem raise_env (p : Pair) (s : Couple) :
    envelope (raise p s) ≤ envelope s * invGap (message p) := by
  unfold envelope
  rw [add_mul]
  exact add_le_add (raise_gap _ _) (raise_gap _ _)

theorem lower_env (p : Pair) (s : Couple) :
    envelope (lower p s) ≤ envelope s * invGap (message p) := by
  unfold envelope
  rw [add_mul]
  exact add_le_add (lower_gap _ _) (lower_gap _ _)

theorem slot_env (v : Msg) (s : Couple) : envelope (slot v s) ≤ envelope s :=
  add_le_add (mul_gap _ _) (mul_gap _ _)

def both (f : Test) (s : Couple) (p : Pair) := f (raise p s) + f (lower p s)

theorem both_meas {f : Test} (hf : Measurable f) :
    Measurable (fun z : Pair × Couple => both f z.2 z.1) :=
  (hf.comp raise_meas).add (hf.comp lower_meas)
theorem both_at {f : Test} (hf : Measurable f) (s : Couple) : Measurable (both f s) :=
  ((both_meas hf).comp measurable_swap).of_uncurry_left

variable (P : Process) {f : Test} {c : ℝ}

def clause (f : Test) (s : Couple) := 2*(∫ v, f (slot v s) ∂P.data.ν)
def site (f : Test) (s : Couple) := (P.rate:ℝ)*(∫ p, both f s p ∂P.data.law)

theorem slot_at (s : Couple) : Measurable (fun v => slot v s) :=
  by unfold slot; fun_prop

theorem clause_meas (hf : Measurable f) : Measurable (clause P f) :=
  measurable_const.mul (hf.comp slot_meas).stronglyMeasurable.integral_prod_left'.measurable

theorem site_meas (hf : Measurable f) : Measurable (site P f) :=
  measurable_const.mul (both_meas hf).stronglyMeasurable.integral_prod_left'.measurable

theorem clause_int (h : Growth f c) (s : Couple) :
    Integrable (fun v => f (slot v s)) P.data.ν ∧ clause P f s ≤ 2*c*envelope s := by
  have he := mean_le (h.meas.comp (slot_at s)) (fun v => h.nonneg _)
    (Mean.const P.data.ν (c*envelope s)) (fun v =>
      (h.le _).trans (mul_le_mul_of_nonneg_left (slot_env v s) h.pos))
  rw [clause,mul_assoc]
  exact ⟨he.1,mul_le_mul_of_nonneg_left he.2 (by norm_num)⟩

theorem site_int (h : Growth f c) (s : Couple) :
    Integrable (both f s) P.data.law ∧ site P f s ≤ 70*c*envelope s := by
  have hm := (mean_pull message_measurable P.data.fixed (gap_mean P)).scale (2*c*envelope s)
  have he := mean_le (both_at h.meas s) (fun p => add_nonneg (h.nonneg _) (h.nonneg _))
    hm (fun p => by
      have hr := (h.le _).trans (mul_le_mul_of_nonneg_left (raise_env p s) h.pos)
      have hl := (h.le _).trans (mul_le_mul_of_nonneg_left (lower_env p s) h.pos)
      unfold both
      linarith only [hr,hl])
  refine ⟨he.1, (mul_le_mul_of_nonneg_left he.2 (show (0:ℝ) ≤ P.rate from P.rate.2)).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right (bound70 P) (mul_nonneg h.pos (env_pos s).le)]

theorem clause_growth (h : Growth f c) : Growth (clause P f) (2*c) :=
  ⟨mul_nonneg (by norm_num) h.pos,clause_meas P h.meas,
    fun _ => mul_nonneg (by norm_num) (integral_nonneg (fun _ => h.nonneg _)),
    fun s => (clause_int P h s).2⟩

theorem site_growth (h : Growth f c) : Growth (site P f) (70*c) :=
  ⟨mul_nonneg (by norm_num) h.pos,site_meas P h.meas,fun _ => mul_nonneg P.rate.2
    (integral_nonneg (fun _ => add_nonneg (h.nonneg _) (h.nonneg _))),
    fun s => (site_int P h s).2⟩

end ThreeSat.Path
