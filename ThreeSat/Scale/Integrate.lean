module
public import ThreeSat.Scale.Linearity
import all ThreeSat.Scale.Linearity
@[expose] public section


/-!
A finite integration theorem. We can restrict the deletion experiment
to good profiles. No derivative estimate on the deletion probabilities
and no control of individual vertex increments is required.
-/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Scale

variable {ι W : Type*} [Fintype ι] [Fintype W]
    {P : Law (Vec ι)} {k : W → Vec ι → ℝ} {h : Vec ι → ℝ} {p : W → ι} {d : W → Vec ι}
    {M L r B : ℝ} {G : Vec ι → Prop}

theorem generator_le (H : ∀ w, Regular P G (k w) h (p w) (d w) M L r)
    (c : W → ℝ) (hc : ∀ x, 0 < P.atom x → G x → balanced k p d x)
    (hb : ∀ x, 0 < P.atom x → ¬ G x → generator h x ≤ B)
    (hz : ∀ x, 0 < P.atom x → ¬ G x → ∀ w, k w x = 0) :
    P.E (generator h) ≤ P.E (bundle k p d h) +
      (∑ w, length (d w) * fee P G (k w) (c w) M L r) + B * P.mass (fun x => ¬G x) := by
  let f (w : W) (x : Vec ι) := k w x * err h (p w) (d w) x
  have he (x : Vec ι) (hx : 0 < P.atom x) :
      generator h x ≤ bundle k p d h x + (∑ w, -f w x) + B * ind (¬G x) := by
    by_cases hG : G x
    · rw [← regroup (hc x hx hG),ind_false (not_not.mpr hG),mul_zero,add_zero]
      simp only [f,err,bundle,mul_sub,sum_neg_distrib,sum_sub_distrib]
      linarith
    · simpa only [bundle,f,hz x hx hG,zero_mul,neg_zero,sum_const_zero,ind_true hG,
        mul_one,zero_add] using hb x hx hG
  apply (P.E_mono_pos he).trans
  rw [Law.E_add,Law.E_add,Law.E_scale,Law.E_sum]
  refine add_le_add (add_le_add le_rfl (sum_le_sum ?_)) le_rfl
  intro w _
  rw [Law.E_neg]
  exact (neg_le_abs _).trans ((H w).bound (c w))

/-- The deletion experiment supplies cost bounds only at intermediate
scales. The initial cost and all errors are kept explicit. -/
theorem integrate {v : ι → ℝ} (hv : valid v) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (N : ℕ) (h : Vec ι → ℝ) (p : W → ι) (d : W → Vec ι) (b : ℝ)
    (step : ∀ t ∈ Set.Ioo a 1, let Q := profile N (along v t)
      ∃ (k : W → Vec ι → ℝ) (c : W → ℝ) (G : Vec ι → Prop) (M L r B : ℝ),
        (∀ w, Regular Q G (k w) h (p w) (d w) M L r) ∧
        (∀ x, 0 < Q.atom x → G x → balanced k p d x) ∧
        (∀ x, 0 < Q.atom x → ¬ G x → generator h x ≤ B) ∧
        (∀ x, 0 < Q.atom x → ¬ G x → ∀ w, k w x = 0) ∧
        Q.E (bundle k p d h) + (∑ w, length (d w) * fee Q G (k w) (c w) M L r) +
          B * Q.mass (fun x => ¬G x) ≤ t*b) :
    (profile N v).E h ≤ (profile N (along v a)).E h + (1-a)*b := by
  obtain ⟨t,ht,he⟩ := slope hv ha N h
  obtain ⟨k,c,G,M,L,r,B,H,hc,hb,hz,hk⟩ := step t ht
  have H' := (generator_le H c hc hb hz).trans hk
  have ht' := ha.1.trans ht.1
  rw [he,mul_div_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ ht').mpr (H'.trans_eq (mul_comm _ _))) (sub_nonneg.mpr ha.2.le)) _

theorem bad_bound {N : ℕ} {v : ι → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ x, |h x| ≤ H) (x : Vec ι) (hx : 0 < (profile N v).atom x) :
    generator h x ≤ (Fintype.card ι:ℝ) * (N * (2*H)) := by
  have hi (i : ι) (_ : i ∈ univ) : part i h x ≤ N * (2*H) := by
    have hu : Δ i h x ≤ 2*H := by
      unfold Δ
      linarith only [(abs_le.mp (hb x)).2,(abs_le.mp (hb (dec i x))).1]
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast profile_cap hx i) (by positivity))
  simpa only [sum_const,card_univ,nsmul_eq_mul] using! sum_le_sum hi

end ThreeSat.Scale
