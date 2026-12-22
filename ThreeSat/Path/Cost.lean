module
public import ThreeSat.Tree.TreeMean
import all ThreeSat.Tree.TreeMean
@[expose] public section


/-!
Two coupled message computations with a common environment. Working with
a two-point cost removes the need to differentiate long paths. We prove
exact secant identities for a single update instead.
-/

open MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

abbrev Couple := Msg × Msg

def ups (z : Joint) (x : Msg) : Msg := ⟨plus z x, (legal z.2).inc_range
  (at_message (Ico_subset_Icc_self x.property) z)⟩
def downs (z : Joint) (x : Msg) : Msg := ⟨minus z x,(legal z.2).dec_range
  (at_message (Ico_subset_Icc_self x.property) z)⟩

def up (z : Joint) (s : Couple) := (ups z s.1,ups z s.2)
def down (z : Joint) (s : Couple) := (downs z s.1,downs z s.2)
def slot (v : Msg) (s : Couple) := (strength (s.1,v),strength (s.2,v))

def invGap (x : Msg) := (1-x.val)⁻¹
def height (P : Process) (x : Msg) := Real.sqrt (P.ctrl.f x)
def diff (s : Couple) := (s.1.val - s.2.val)^2
def cost (P : Process) (s : Couple) := diff s * (height P s.1 * height P s.2)
def odds (s : Couple) := diff s * (invGap s.1 * invGap s.2)
def radial (s : Couple) := (Real.sqrt s.1.val - Real.sqrt s.2.val)^2

@[fun_prop] theorem ups_meas : Measurable (fun z : Joint × Msg => ups z.1 z.2) := by
  unfold ups plus inc free
  apply Measurable.subtype_mk
  fun_prop
@[fun_prop] theorem downs_meas : Measurable (fun z : Joint × Msg => downs z.1 z.2) := by
  unfold downs minus dec
  apply Measurable.subtype_mk
  fun_prop
@[fun_prop] theorem up_meas : Measurable (fun z : Joint × Couple => up z.1 z.2) :=
  by unfold up ups plus inc free; apply Measurable.prodMk <;> apply Measurable.subtype_mk <;> fun_prop
@[fun_prop] theorem down_meas : Measurable (fun z : Joint × Couple => down z.1 z.2) :=
  by unfold down downs minus dec; apply Measurable.prodMk <;> apply Measurable.subtype_mk <;> fun_prop
@[fun_prop] theorem slot_meas : Measurable (fun z : Msg × Couple => slot z.1 z.2) := by
  unfold slot
  fun_prop
@[fun_prop] theorem invGap_meas : Measurable invGap := by unfold invGap; fun_prop
@[fun_prop] theorem diff_meas : Measurable diff := by unfold diff; fun_prop
@[fun_prop] theorem odds_meas : Measurable odds := by unfold odds; fun_prop
@[fun_prop] theorem radial_meas : Measurable radial := by unfold radial; fun_prop

theorem hp (P : Process) (x : Msg) : 0 < height P x := Real.sqrt_pos.mpr (P.ctrl.positive x)
theorem hs (P : Process) (x : Msg) : height P x ^ 2 = P.ctrl.f x := Real.sq_sqrt (P.ctrl.positive x).le
theorem ip (x : Msg) : 0 < invGap x := inv_pos.mpr (sub_pos.mpr x.2.2)
theorem il (x : Msg) : 1 ≤ invGap x :=
  one_le_inv₀ (sub_pos.mpr x.2.2) |>.mpr (sub_le_self _ x.2.1)

theorem hl (P : Process) (x : Msg) : 1 ≤ height P x := by
  nlinarith only [hp P x,hs P x, (il x).trans (P.ctrl.compare x x.property).1]

theorem hn (s : Couple) : 0 ≤ diff s := sq_nonneg _
theorem cn (P : Process) (s : Couple) : 0 ≤ cost P s :=
  mul_nonneg (hn s) (mul_nonneg (hp P _).le (hp P _).le)
theorem on (s : Couple) : 0 ≤ odds s :=
  mul_nonneg (hn s) (mul_nonneg (ip _).le (ip _).le)
theorem rn (s : Couple) : 0 ≤ radial s := sq_nonneg _

theorem unit_sq {x : ℝ} (hx : |x| ≤ 1) : x^2 ≤ 1 := by
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2

theorem diff_le (s : Couple) : diff s ≤ 1 := by
  apply unit_sq
  rw [abs_le]
  constructor <;> linarith only [s.1.2.2,s.1.2.1,s.2.2.2,s.2.2.1]

theorem diff_cost (P : Process) (s : Couple) : diff s ≤ cost P s :=
  le_mul_of_one_le_right (hn s) (one_le_mul_of_one_le_of_one_le (hl P _) (hl P _))

theorem cost_upper (P : Process) (s : Couple) :
    cost P s ≤ P.ctrl.K * (invGap s.1 + invGap s.2) := by
  refine (mul_le_of_le_one_left (mul_nonneg (hp P _).le (hp P _).le) (diff_le s)).trans ?_
  have h₀ (x : Msg) : height P x ^ 2 ≤ 2 * P.ctrl.K * invGap x := by
    rw [hs]
    exact (P.ctrl.compare x x.property).2
  linarith only [h₀ s.1,h₀ s.2,sq_nonneg (height P s.1-height P s.2)]

theorem odds_upper (s : Couple) : odds s ≤ invGap s.1 + invGap s.2 := by
  have ha := sub_pos.mpr s.1.2.2
  have hb := sub_pos.mpr s.2.2.2
  unfold odds diff invGap
  field_simp
  nlinarith only [mul_nonneg s.1.2.1 ha.le,mul_nonneg s.2.2.1 hb.le,mul_nonneg ha.le hb.le]

theorem radial_upper (s : Couple) : radial s ≤ 1 := by
  apply unit_sq
  rw [abs_le]
  have hi (x : Msg) : Real.sqrt x.val ≤ 1 := Real.sqrt_le_one.mpr x.2.2.le
  constructor <;> linarith only [hi s.1,hi s.2,Real.sqrt_nonneg s.1.val,Real.sqrt_nonneg s.2.val]

end ThreeSat.Path
