module
public import ThreeSat.Scale.Integrate
import all ThreeSat.Scale.Integrate
@[expose] public section


/-!
A size bias and a bounded deletion barely change the profile mixture.
The type W can include the hidden tuple and the matched subset.
-/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Scale

variable {ι W : Type*}

def shift (d : W → Vec ι) (z : Vec ι × W) := (move (d z.2) z.1,z.2)

theorem shift_prod (P : Law (Vec ι)) (Q : Law W) (d : W → Vec ι) :
    ((P.prod Q).map (shift d)).tv (P.prod Q) ≤ Q.E fun w => P.tv (P.map (move (d w))) := by
  let f := ((P.prod Q).map (shift d)).chooseTest (P.prod Q)
  change P.E (fun x => Q.E fun w => f (move (d w) x,w)) -
    P.E (fun x => Q.E fun w => f (x,w)) ≤ _
  rw [P.E_comm,P.E_comm Q (fun x w => f (x,w)),← Law.E_sub]
  apply Q.E_mono
  intro w
  rw [Law.tv_comm]
  exact (P.map (move (d w))).test_le P (fun x => f (x,w)) (fun _ => Law.test_range _ _ _)

variable {P : Law (Vec ι)} {Q : Law W} {B : Law (Vec ι × W)} {δ : ℝ}

theorem shift_tv (h : B.tv (P.prod Q) ≤ δ) (d : W → Vec ι) :
    (B.map (shift d)).tv (P.prod Q) ≤ δ + Q.E (fun w => P.tv (P.map (move (d w)))) :=
  (Law.tv_triangle _ ((P.prod Q).map (shift d)) _).trans
    (add_le_add ((B.tv_map _ _).trans h) (shift_prod P Q d))

theorem shift_marginal (h : B.tv (P.prod Q) ≤ δ) (d : W → Vec ι) :
    (B.map Prod.fst).tv (B.map fun z => move (d z.2) z.1) ≤
      2*δ + Q.E (fun w => P.tv (P.map (move (d w)))) := by
  have h₀ := (B.tv_map (P.prod Q) Prod.fst).trans h
  have h₁ := ((B.map (shift d)).tv_map (P.prod Q) Prod.fst).trans (shift_tv h d)
  rw [Law.prod_fst] at h₀ h₁
  rw [Law.tv_comm] at h₁
  rw [two_mul,add_assoc]
  exact (Law.tv_triangle _ P _).trans (add_le_add h₀ h₁)

variable [Fintype W]

def Represents (P : Law (Vec ι)) (B : Law (Vec ι × W)) (k : W → Vec ι → ℝ) (b : ℝ) :=
  ∀ f : Vec ι × W → ℝ, b * B.E f = P.E fun x => ∑ w, k w x * f (x,w)

theorem Represents.norm {k : W → Vec ι → ℝ} {b : ℝ} (h : Represents P B k b) :
    b = P.E fun x => ∑ w, k w x := by simpa using h (fun _ => 1)

theorem Represents.tv {k : W → Vec ι → ℝ} {b : ℝ} (h : Represents P B k b)
    (Q : Law W) (c : ℝ) :
    b * B.tv (P.prod Q) ≤ 2 * ∑ w, P.E (fun x => |k w x - c*Q.atom w|) := by
  let f := B.chooseTest (P.prod Q)
  let R := ∑ w, P.E (fun x => |k w x - c*Q.atom w|)
  have ht (x : Vec ι) : c * Q.E (fun w => f (x,w)) =
      ∑ w, (c*Q.atom w)*f (x,w) := by
    rw [Q.E_full,Finset.mul_sum]
    simp only [mul_assoc]
  have hb : |b*B.E f - c*(P.prod Q).E f| ≤ R := by
    rw [h,Law.E_prod,← Law.E_scale,← Law.E_sub]
    unfold R
    rw [← Law.E_sum]
    apply (P.E_abs _).trans
    apply P.E_mono
    intro x
    rw [ht,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro w _
    rw [← sub_mul,abs_mul,abs_of_nonneg (Law.test_range B (P.prod Q) _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (Law.test_range B (P.prod Q) _).2
  have hc : |b-c| ≤ R := by
    have hu : ∑ w, Q.atom w = 1 := by simpa using (Q.E_full (fun _ => 1)).symm
    rw [h.norm]
    unfold R
    rw [← Law.E_sum]
    have he : c = P.E (fun _ => ∑ w, c*Q.atom w) := by rw [Law.E_const,← mul_sum,hu,mul_one]
    conv_lhs => arg 1; rhs; rw [he]
    rw [← Law.E_sub]
    apply (P.E_abs _).trans
    apply P.E_mono
    intro x
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hf : (P.prod Q).E f ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Law.E_nonneg _ (fun _ => (Law.test_range B (P.prod Q) _).1),
      Law.E_le _ (fun _ _ => (Law.test_range B (P.prod Q) _).2)⟩
  have hw := (mul_le_mul_of_nonneg_right (neg_le_abs (b-c)) hf.1).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hf.2).trans hc)
  change b*(B.E f - (P.prod Q).E f) ≤ 2*R
  linarith only [hw,(abs_le.mp hb).2]

theorem represents_restrict (P : Law (Vec ι)) (g : Vec ι → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hp : 0 < P.E g) (K : Vec ι → Law W) :
    Represents P ((P.restrict g hg hp).joint K) (fun w x => g x * (K x).atom w) (P.E g) := by
  intro f
  rw [Law.E_joint,Law.restrict]
  dsimp only
  rw [mul_div_cancel₀ _ hp.ne']
  apply P.E_congr
  intro x
  rw [Law.E_full,Finset.mul_sum]
  simp only [mul_assoc]

end ThreeSat.Scale
