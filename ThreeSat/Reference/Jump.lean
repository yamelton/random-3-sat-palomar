module
public import ThreeSat.Propagation.Shift
import all ThreeSat.Propagation.Shift
@[expose] public section


/-! The exact one-step distribution of a finite trial. The trial's
coordinates and weights have denominator 2^65. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


abbrev Atoms := List (ℕ × ℕ)

def unit : ℤ := 2^65
def square : ℤ := 2^130
def scale : ℤ := 2^150
def den : ℤ := 2^154

def marks (L : Atoms) : Rule :=
  L.flatMap fun p => L.map fun q =>
    (square - p.1*q.1, (p.2:ℤ)*q.2*2^20)

def checkMarks (L : Atoms) :=
  decide (mass (marks L) = scale) &&
    (marks L).all fun p => decide (0 < p.1 ∧ p.1 ≤ square ∧ 0 ≤ p.2)

noncomputable def act (L : Atoms) : Operator :=
  fun f x => eval square (marks L) (fun u => f (x*u)) / scale

def raw (L : Atoms) (s : ℤ) := (marks L).map fun p => (s*p.1,p.2)

theorem square_pos : 0 < square := by norm_num [square]
theorem scale_pos : 0 < scale := by norm_num [scale]
theorem den_pos : 0 < den := by norm_num [den]

theorem act_raw (L : Atoms) (s : ℤ) (f : ℝ → ℝ) :
    (scale:ℝ)*act L f (s/(2:ℝ)^24) = eval den (raw L s) f := by
  rw [act,mul_div_cancel₀ _ (by exact_mod_cast scale_pos.ne')]
  simp only [eval,raw,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  congr 2
  norm_num [square,den]
  ring

theorem act_mul (L : Atoms) (f : ℝ → ℝ) (a b : ℝ) :
    act L f (a*b) = act L (fun x => f (a*x)) b := by simp [act,mul_assoc]

theorem test_add {M N : ℝ} {f g : ℝ → ℝ} (hf : Test f M) (hg : Test g N) :
    Test (fun x => f x + g x) (M+N) := by
  obtain ⟨F,hd,hb,he⟩ := hf.ext
  obtain ⟨G,hd',hb',he'⟩ := hg.ext
  refine ⟨add_nonneg hf.pos hg.pos,(fun z => F z+G z),hd.add hd',fun z hz =>
    (norm_add_le _ _).trans (add_le_add (hb z hz) (hb' z hz)),fun x hx => ?_⟩
  dsimp only
  rw [he x hx,he' x hx,Complex.ofReal_add]

theorem test_mul {M b : ℝ} {f : ℝ → ℝ} (hf : Test f M) (hb : 0 ≤ b) :
    Test (fun x => b*f x) (b*M) := by
  obtain ⟨F,hd,h,h'⟩ := hf.ext
  refine ⟨mul_nonneg hb hf.pos,(fun z => (b:ℂ)*F z),hd.const_mul _,fun z hz => ?_,
    fun x hx => by dsimp only; rw [h' x hx,Complex.ofReal_mul]⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (h z hz) hb

theorem eval_test {M : ℝ} {f : ℝ → ℝ} (hf : Test f M) {J : Rule}
    (hj : ∀ p ∈ J, 0 < p.1 ∧ p.1 ≤ square ∧ 0 ≤ p.2) :
    Test (fun x => eval square J (fun u => f (x*u))) ((mass J:ℝ)*M) := by
  induction J with
  | nil =>
    simp only [eval_nil,mass,List.map_nil,List.sum_nil,Int.cast_zero,zero_mul]
    exact ⟨le_rfl,fun _ => 0,by fun_prop,fun _ _ => by simp,fun _ _ => by simp⟩
  | cons p J ih =>
    obtain ⟨a,b,c⟩ := hj p (List.mem_cons_self ..)
    have hh : (0:ℝ) < square := by exact_mod_cast square_pos
    have hu : (p.1:ℝ)/square ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by exact_mod_cast a.le) hh.le,(div_le_one hh).mpr (by exact_mod_cast b)⟩
    have hw : (0:ℝ) ≤ p.2 := by exact_mod_cast c
    have hg := test_add (test_mul (hf.scale hu) hw) (ih (fun _ hx => hj _ (List.mem_cons_of_mem _ hx)))
    rw [show mass (p::J) = p.2 + mass J by simp [mass],Int.cast_add,add_mul]
    simpa only [eval_cons,mul_comm ((p.1:ℝ)/square)] using hg

theorem act_test {L : Atoms} (ok : checkMarks L) {f M} (hf : Test f M) : Test (act L f) M := by
  simp only [checkMarks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have he := eval_test hf ok.2
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have hh := test_mul he (inv_pos.mpr hs).le
  rw [ok.1,inv_mul_cancel_left₀ hs.ne'] at hh
  unfold act
  simpa only [div_eq_inv_mul] using hh

end ThreeSat.Reference
