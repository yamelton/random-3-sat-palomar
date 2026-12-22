module
public import ThreeSat.Law.Hellinger
import all ThreeSat.Law.Hellinger
@[expose] public section


/-!
The worst normalized increment of triangular discrimination over
all possible prefix masses. Its variational formula works directly
with test functions of the final output, even for an adaptive kernel.
-/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Y : Type*} (P Q : Law Ω)

def leftPay (a : ℝ) := 2*a-a^2
def rightPay (a : ℝ) := 2*a+a^2

theorem pay_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (a : ℝ) :
    p*leftPay a - q*rightPay a ≤ tri p q := by
  have he := tri_young hp hq |a|
  have hh : a*(p-q) ≤ |a| * |p-q| := (le_abs_self _).trans_eq (abs_mul _ _)
  rw [sq_abs] at he
  unfold leftPay rightPay
  linarith only [he,hh]

theorem pay_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p*leftPay (skew p q) - q*rightPay (skew p q) = tri p q := by
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · simp [leftPay,rightPay,skew,tri,← h]
  unfold leftPay rightPay skew tri
  field_simp
  ring

def pay (p q : ℝ) (f : Ω → ℝ) :=
  p*P.E (fun x => leftPay (f x)) - q*Q.E (fun x => rightPay (f x))

theorem pay_sum {s : Finset Ω} (hs : P.support ⊆ s) (ht : Q.support ⊆ s)
    (p q : ℝ) (f : Ω → ℝ) :
    P.pay Q p q f =
      ∑ x ∈ s, (p*P.atom x*leftPay (f x) - q*Q.atom x*rightPay (f x)) := by
  rw [pay,P.E_eq_on s hs,Q.E_eq_on s ht,mul_sum,mul_sum,sum_sub_distrib]
  simp only [mul_assoc]

def Charges (t : ℝ) :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → ∀ f : Ω → ℝ, P.pay Q p q f ≤ tri p q + 4*p*t

theorem charges_triangle : P.Charges Q (P.triangle Q) := by
  intro p q hp hq f
  let s := P.support ∪ Q.support
  have hs : P.support ⊆ s := subset_union_left
  have ht : Q.support ⊆ s := subset_union_right
  rw [pay_sum P Q hs ht]
  apply le_trans _ (tri_sum P Q hp hq hs ht)
  exact sum_le_sum fun x _ => pay_le (mul_nonneg hp (P.atom_nn _))
    (mul_nonneg hq (Q.atom_nn _)) _

theorem Charges.tv {P Q : Law Ω} {t : ℝ} (h : P.Charges Q t) : P.tv Q ^ 2 ≤ 2*t := by
  let f (x : Ω) := skew (P.atom x) (Q.atom x)
  have he := h 1 1 zero_le_one zero_le_one f
  rw [pay_sum _ _ (s := P.support ∪ Q.support) subset_union_left subset_union_right] at he
  simp only [f,one_mul,pay_eq (P.atom_nn _) (Q.atom_nn _),show tri 1 1 = 0 by simp [tri]]
    at he
  change P.triangle Q ≤ _ at he
  linarith only [P.tv_tri Q,he]

theorem Charges.nonneg {P Q : Law Ω} {t : ℝ} (h : P.Charges Q t) : 0 ≤ t :=
  by linarith only [h.tv,sq_nonneg (P.tv Q)]

def drift := sInf {t | P.Charges Q t}

theorem drift_le {t : ℝ} (h : P.Charges Q t) : P.drift Q ≤ t :=
  csInf_le ⟨0,fun _ hu => Charges.nonneg (show P.Charges Q _ from hu)⟩ h

theorem charges_drift : P.Charges Q (P.drift Q) := by
  have hc : IsClosed {t | P.Charges Q t} := by
    simp only [Charges,Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  exact hc.csInf_mem ⟨_,P.charges_triangle Q⟩ ⟨0,fun _ hu =>
    Charges.nonneg (show P.Charges Q _ from hu)⟩

theorem drift_nn : 0 ≤ P.drift Q := (P.charges_drift Q).nonneg
theorem tv_drift : P.tv Q^2 ≤ 2*P.drift Q := (P.charges_drift Q).tv

theorem drift_hel : P.drift Q ≤ 2*P.hellinger Q :=
  (P.drift_le Q (P.charges_triangle Q)).trans (P.triangle_compare Q).2

theorem drift_tv : P.drift Q ≤ 4*P.tv Q :=
  (P.drift_hel Q).trans (by linarith only [(P.hel_range Q).2])

@[simp] theorem drift_self : P.drift P = 0 :=
  (P.drift_tv P |>.trans_eq (by simp)).antisymm (P.drift_nn P)

theorem drift_map (f : Ω → Γ) : (P.map f).drift (Q.map f) ≤ P.drift Q :=
  drift_le _ _ fun p q hp hq g => P.charges_drift Q p q hp hq (g ∘ f)

end ThreeSat.Discrete.Law
