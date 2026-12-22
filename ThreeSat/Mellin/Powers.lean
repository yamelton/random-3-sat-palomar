module
public import ThreeSat.Blind.Merge
import all ThreeSat.Blind.Merge
@[expose] public section


/-! The two Mellin variables and their multiplicative characters.
The convention at a vanishing posterior gap is built into complex power. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


abbrev Front := {z : ℂ // 1/2 ≤ z.re}
abbrev Rear := {z : ℂ // -1/2 ≤ z.re}
abbrev Node := Front × Rear

def unit : Front := ⟨1,by norm_num⟩
def wave (z : ℂ) (a : ℝ) : ℂ := (a:ℂ)^z
def atom (s : Front) (a : ℝ) : ℂ := wave s.val a - a
def character (s : Front) (t : Rear) (p : Point) :=
  wave s.val (post p) * wave t.val (pre p)
def signal (s : Front) (t : Rear) (p : Point) :=
  atom s (post p) * wave t.val (pre p)

@[fun_prop] theorem wave_m : Measurable (fun z : ℂ × ℝ => wave z.1 z.2) := by
  unfold wave; fun_prop

@[fun_prop] theorem atom_m : Measurable (fun z : Front × ℝ => atom z.1 z.2) := by
  unfold atom wave; fun_prop

@[fun_prop] theorem character_m :
    Measurable (fun z : Node × Point => character z.1.1 z.1.2 z.2) := by
  unfold character wave; fun_prop

@[fun_prop] theorem signal_m :
    Measurable (fun z : Node × Point => signal z.1.1 z.1.2 z.2) := by
  unfold signal atom wave; fun_prop

theorem signal_def (s : Front) (t : Rear) (p : Point) :
    signal s t p = character s t p - character unit t p := by
  simp [signal,atom,character,unit,wave,sub_mul]

theorem front_pos (s : Front) : 0 < s.val.re := lt_of_lt_of_le (by norm_num) s.2
theorem front_ne (s : Front) : s.val ≠ 0 :=
  fun h => (front_pos s).ne' (congrArg Complex.re h)

theorem wave_zero (s : Front) : wave s.val 0 = 0 := by
  rw [wave,Complex.ofReal_zero,Complex.zero_cpow (front_ne _)]

theorem wave_one (z : ℂ) : wave z 1 = 1 := by simp [wave]

theorem wave_exp {a : ℝ} (ha : 0 < a) (z : ℂ) :
    wave z a = Complex.exp (Real.log a*z) := by
  rw [wave,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log ha.le]

theorem wave_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    wave z (a*b) = wave z a*wave z b := by
  rw [wave_exp (mul_pos ha hb),wave_exp ha,wave_exp hb,Real.log_mul ha.ne' hb.ne',
    Complex.ofReal_add,add_mul,Complex.exp_add]

theorem front_prod {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Front) :
    wave s.val (a*b) = wave s.val a * wave s.val b := by
  rcases ha.eq_or_lt with h|h
  · subst a; simp [wave_zero]
  rcases hb.eq_or_lt with h'|h'
  · subst b; simp [wave_zero]
  exact wave_prod h h' _

theorem character_join (s : Front) (t : Rear) (z : Duo) :
    character s t (join z) = character s t z.1*character s t z.2 := by
  rw [character,join_pre,join_post,front_prod (post_ok _).1 (post_ok _).1,
    wave_prod (pre_ok _).1 (pre_ok _).1]
  unfold character; ring

theorem char_prod (s : Front) (t : Rear) {ι : Type} (v : ι → Point) (I : Finset ι) :
    wave s.val (∏ i ∈ I, post (v i)) * wave t.val (∏ i ∈ I, pre (v i)) =
      ∏ i ∈ I, character s t (v i) := by
  induction I using Finset.induction_on with
  | empty => simp [wave_one]
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi,
      front_prod (post_ok _).1 (prod_nonneg fun _ _ => (post_ok _).1),
      wave_prod (pre_ok _).1 (prod_pos fun _ _ => (pre_ok _).1),← ih,character]
    ring

theorem char_batch (s : Front) (t : Rear) (n : ℕ) (v : Fin n → Point) :
    character s t (atLeastOne n v) = ∏ i, character s t (v i) := by
  rw [character,post,pre,batch_X,batch_x]
  exact char_prod s t v _

theorem front_le {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (s : Front) :
    ‖wave s.val a‖ ≤ 1 := by
  rw [wave,Complex.norm_cpow_eq_rpow_re_of_nonneg ha.1 (front_pos s).ne']
  exact Real.rpow_le_one ha.1 ha.2 (front_pos s).le

theorem rear_le {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (t : Rear) :
    ‖wave t.val a‖ ≤ a⁻¹ := by
  rw [wave,Complex.norm_cpow_eq_rpow_re_of_pos ha.1,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2 (by linarith only [t.2])

theorem rear_sq {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (t : Rear) :
    ‖wave t.val a‖^2 ≤ a⁻¹ := by
  rw [wave,Complex.norm_cpow_eq_rpow_re_of_pos ha.1,← Real.rpow_mul_natCast ha.1.le,
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2 (by push_cast; linarith only [t.2])

theorem char_le (s : Front) (t : Rear) (p : Point) : ‖character s t p‖ ≤ xGap p := by
  rw [character,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (front_le (post_ok p) _)).trans
    (rear_le (pre_ok p) _)

theorem signal_le (s : Front) (t : Rear) (p : Point) : ‖signal s t p‖ ≤ xGap p+xGap p := by
  rw [signal_def]
  exact (norm_sub_le _ _).trans (add_le_add (char_le _ _ _) (char_le _ _ _))

end ThreeSat.Mellin

