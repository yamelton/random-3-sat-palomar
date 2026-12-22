module
public import ThreeSat.Cavity.Stability
import all ThreeSat.Cavity.Stability
public import ThreeSat.Law.Array
import all ThreeSat.Law.Array
@[expose] public section


/-! Continuity of size-weighted posterior tests, without a lower
bound on the normalizing constant. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity
variable {Ω Γ G I S J A : Type*}

theorem tilt_weight {ψ : Ω → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x, ψ x ∈ Set.Icc (0:ℝ) B) (P Q : Law Ω) :
    P.E ψ * (tilt P ψ).tv (tilt Q ψ) ≤ 4*B*P.tv Q := by
  let f := (tilt P ψ).chooseTest (tilt Q ψ)
  have he (x : Ω) : f x ∈ Set.Icc (0:ℝ) 1 := Law.test_range _ _ x
  have hn := fun x => (h x).1
  have hc := P.bounded_diff Q hb ψ fun x => (abs_of_nonneg (hn x)).le.trans (h x).2
  have hf := P.bounded_diff Q hb (fun x => ψ x * f x) fun x => by
    rw [abs_of_nonneg (mul_nonneg (hn x) (he x).1)]
    exact (mul_le_of_le_one_right (hn x) (he x).2).trans (h x).2
  rw [← tilt_eq P hn,← tilt_eq Q hn] at hf
  have h₀ : 0 ≤ (tilt Q ψ).E f := Law.E_nonneg _ fun _ => (he _).1
  have h₁ : (tilt Q ψ).E f ≤ 1 := Law.E_le _ fun _ _ => (he _).2
  have hp := mul_le_mul_of_nonneg_right (abs_le.mp hc).1 h₀
  have hq := mul_le_mul_of_nonneg_left h₁ ((abs_nonneg _).trans hc)
  change P.E ψ * ((tilt P ψ).E f - (tilt Q ψ).E f) ≤ _
  linarith only [hp,hq,(abs_le.mp hf).2]

theorem tilt_test {ψ : Ω → ℝ} {B L : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L)
    (h : ∀ x, ψ x ∈ Set.Icc (0:ℝ) B) (P Q : Law Ω) (f : Law Ω → ℝ)
    (hf : ∀ q, |f q| ≤ 1) (hd : ∀ q p, |f q - f p| ≤ L * q.tv p) :
    |P.E ψ * f (tilt P ψ) - Q.E ψ * f (tilt Q ψ)| ≤ (4*L+2)*B*P.tv Q := by
  have hn := P.E_nonneg (fun x => (h x).1)
  have hc := P.bounded_diff Q hb ψ fun x => (abs_of_nonneg (h x).1).le.trans (h x).2
  apply le_trans (abs_sub_le _ (P.E ψ * f (tilt Q ψ)) _)
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hn]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hd _ _) hn)
    ((mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans hc))
  linarith only [mul_le_mul_of_nonneg_left (tilt_weight hb h P Q) hl]

end ThreeSat.Cavity

namespace ThreeSat.Discrete.Law
variable {J Ω : Type*} [Fintype J]

theorem E_pick (P : J → Law Ω) (j : J) (f : Ω → ℝ) :
    (tensor P).E (fun q => f (q j)) = (P j).E f := by
  have H := tensor_mul P (fun i x => if i = j then f x else 1)
  have he (k : J) : (P k).E (fun x => if k = j then f x else 1) =
      if k = j then (P k).E f else 1 := by by_cases h : k = j <;> simp [h]
  simpa only [he,Finset.prod_ite_eq',Finset.mem_univ,if_true] using H

theorem E_picks (P : J → Law Ω) (f : J → Ω → ℝ) :
    (tensor P).E (fun x => ∑ j, f j (x j)) = ∑ j, (P j).E (f j) := by
  rw [Law.E_sum]
  exact sum_congr rfl fun j _ => E_pick P _ _

end ThreeSat.Discrete.Law
