module
public import ThreeSat.Tree.Process
import all ThreeSat.Tree.Process
@[expose] public section


/-! The weight used to count supports, before and after a warning insertion. -/

open MeasureTheory Set ThreeSat.Stability
noncomputable section

namespace ThreeSat.Tree

def weight (p : Pair) : ℝ := fieldFree p * g (U p)

def response (p : Pair) (x : Msg) : ℝ :=
  fieldFree p / (1 - W p * (x:ℝ)) * g (inc (U p) (W p) x)

def inserted (p : Pair) (x : Msg) := (p.1, combine (strengthGap x) p.2)

@[fun_prop] theorem weight_meas : Measurable weight := by unfold weight g; fun_prop

@[fun_prop] theorem response_meas :
    Measurable (fun z : Pair × Msg => response z.1 z.2) := by
  unfold response g inc free
  fun_prop

@[fun_prop] theorem inserted_meas :
    Measurable (fun z : Pair × Msg => inserted z.1 z.2) := by
  unfold inserted
  exact (measurable_fst.comp measurable_fst).prodMk (combine_meas.comp
    ((strengthGap_meas.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))

theorem g_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : g x ∈ Icc (1:ℝ) 2 := by
  have hp := sub_pos.mpr (mul_mem ⟨a_pos.le,a_lt_one⟩ hx).2
  rw [g,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  unfold a
  constructor <;> linarith [hx.1,hx.2]

theorem g_mono {x y : ℝ} (hx : x ≤ y) (hy : y ∈ Icc (0:ℝ) 1) : g x ≤ g y :=
  one_div_le_one_div_of_le (sub_pos.mpr (mul_mem ⟨a_pos.le,a_lt_one⟩ hy).2)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hx a_pos.le) _)

theorem weight_range (p : Pair) : weight p ∈ Icc (0:ℝ) 2 := by
  have h := g_bounds (Ico_subset_Icc_self (legal p).first)
  have he : fieldFree p ≤ 1 :=
    (sub_le_self _ (legal p).right).trans (sub_le_self _ (legal p).left)
  exact ⟨mul_nonneg (legal p).free_pos.le (zero_le_one.trans h.1),
    (mul_le_of_le_one_left (zero_le_one.trans h.1) he).trans h.2⟩

theorem response_range (p : Pair) (x : Msg) : response p x ∈ Icc (0:ℝ) 2 := by
  have h := g_bounds (Ico_subset_Icc_self ((legal p).inc_range x.property))
  have he : fieldFree p ≤ 1-W p*(x:ℝ) := by
    unfold fieldFree free
    linarith only [(legal p).left,mul_le_of_le_one_right (legal p).right x.2.2.le]
  have hd := (legal p).swap.denom x.property
  exact ⟨mul_nonneg (div_nonneg (legal p).free_pos.le hd.le) (zero_le_one.trans h.1),
    (mul_le_of_le_one_left (zero_le_one.trans h.1) ((div_le_one hd).mpr he)).trans h.2⟩

theorem norm_insert (p : Pair) (x : Msg) :
    Stability.norm (inserted p x).1 (inserted p x).2 =
      Stability.norm p.1 p.2 * (1-W p*(x:ℝ)) := by
  have hn := norm_pos p.1.property p.2.property
  change Stability.norm p.1 ((1-(x:ℝ))*(p.2:ℝ)) =
    Stability.norm p.1 p.2 * (1-root p.2 p.1*(x:ℝ))
  rw [root,norm_comm (p.2:ℝ) p.1, mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hn.ne']
  unfold Stability.norm
  ring

theorem free_insert (p : Pair) (x : Msg) :
    fieldFree (inserted p x) = (1-(x:ℝ)) * fieldFree p / (1-W p*(x:ℝ)) := by
  have h (z : Pair) : fieldFree z = z.1.val*z.2.val/Stability.norm z.1 z.2 :=
    free_eq z.1.property z.2.property
  rw [h,h,norm_insert]
  change p.1.val*((1-(x:ℝ))*p.2.val) / _ = _
  rw [← div_div]
  ring

theorem u_insert (p : Pair) (x : Msg) :
    U (inserted p x) = inc (U p) (W p) x := by
  change (inserted p x).1.val * (1-(inserted p x).2.val) / Stability.norm _ _ =
    (p.1.val*(1-p.2.val)/Stability.norm p.1 p.2 + fieldFree p*x)/(1-W p*(x:ℝ))
  rw [norm_insert,show fieldFree p = p.1.val*p.2.val/Stability.norm p.1 p.2 from
    free_eq p.1.property p.2.property]
  change p.1.val*(1-(1-(x:ℝ))*p.2.val)/_ = _
  rw [← div_div]
  ring

theorem weight_insert (p : Pair) (x : Msg) :
    weight (inserted p x) = (1-(x:ℝ)) * response p x := by
  rw [weight,free_insert,u_insert,response]
  ring

theorem response_eq (p : Pair) (x : Msg) :
    response p x = base₃ (U p) (W p) / (1-c (U p) (W p)*(x:ℝ)) := by
  have h := (legal p).swap.denom x.property
  have he : 1-a*inc (U p) (W p) x = (1-a*U p)*(1-c (U p) (W p)*(x:ℝ))/(1-W p*(x:ℝ)) := by
    unfold inc c
    rw [mul_div_assoc',sub_div' h.ne']
    congr 1
    field_simp [(legal p).dena_pos.ne']
    ring
  rw [response,g,he,base₃,fieldFree]
  generalize 1-W p*(x:ℝ) = y at *
  field_simp

theorem response_lower (p : Pair) (x : Msg) : weight p ≤ response p x := by
  have he : weight p = base₃ (U p) (W p) := by unfold weight base₃ fieldFree g; ring
  rw [he,response_eq,le_div_iff₀ (sub_pos.mpr
    (mul_mem (legal p).c_range (Ico_subset_Icc_self x.property)).2)]
  exact mul_le_of_le_one_right (legal p).base₃_pos.le
    (sub_le_self _ (mul_nonneg (legal p).c_range.1 x.2.1))

theorem response_upper (p : Pair) (x : Msg) :
    (1-a*(x:ℝ))*response p x ≤ (1-slope x)*p.1.val + slope x*p.2.val := by
  have l := legal p
  have hx := Ico_subset_Icc_self x.property
  have he := mul_le_mul_of_nonneg_left (chord _ _ l.c_range hx) l.base₃_pos.le
  have h₀ : base₃ (U p) (W p) ≤ p.1.val := by
    refine le_trans ?_ (free_ratio p.1.property p.2.property).le
    exact div_le_div_of_nonneg_left l.free_pos.le l.u_gap
      (sub_le_sub_left (mul_le_of_le_one_left l.left a_lt_one.le) _)
  have h₁ : base₃ (U p) (W p) * ((1-a)/(1-c (U p) (W p))) = p.2.val := by
    have hg : free (U p) (W p)/(1-W p) = p.2.val := by
      rw [show free (U p) (W p) = free (W p) (U p) by unfold free; ring]
      exact free_ratio p.2.property p.1.property
    rw [l.one_c,base₃]
    refine Eq.trans ?_ hg
    field_simp [l.w_gap.ne',l.dena_pos.ne',(sub_pos.mpr a_lt_one).ne']
  have hi := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (slope_range hx).2)
  rw [response_eq,← h₁]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,hi]

end ThreeSat.Tree
