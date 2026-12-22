module
public import ThreeSat.Model.Test
import all ThreeSat.Model.Test
public import ThreeSat.Cavity.Tilt
import all ThreeSat.Cavity.Tilt
@[expose] public section


/-! Regularity of an update tested against one bounded Lipschitz function. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

open ThreeSat.Cavity

variable {T} {J Y : Type} [Fintype J]

theorem tensor_smooth (d : J → T.Kind) (f : (J → T.Msg) → ℝ)
    {B L : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hf : ∀ q, |f q| ≤ B)
    (hd : ∀ q p, |f q - f p| ≤ L * ∑ i, (q i).tv (p i)) :
    T.Smooth (fun Q => (Law.tensor (fun j => Q (d j))).E f) := by
  let c := (Fintype.card J:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨B+(L+2*B)*c,by positivity,?_,?_⟩
  · intro Q
    exact (Law.E_abs _ _).trans <| Law.E_le _ fun q _ =>
      (hf q).trans (le_add_of_nonneg_right (by positivity))
  · intro A P Q m n
    let V := Law.tensor (fun j => P (d j))
    let U := Law.tensor (fun j => Q (d j))
    let F (φ : A → T.Msg) (x : J → A) := f (fun j => φ (x j))
    let R := T.samplingCost P Q m n
    have hr : 0 ≤ R := T.sampling_nn P Q m n
    have he (j : J) := T.sampling_part P Q m n (d j)
    have h₁ : |V.E (F m) - V.E (F n)| ≤ L*(c*R) := by
      rw [← Law.E_sub]
      apply le_trans (V.E_abs _)
      have H := V.E_mono fun x => hd (fun j => m (x j)) (fun j => n (x j))
      rw [Law.E_scale] at H
      refine H.trans (mul_le_mul_of_nonneg_left ?_ hl)
      unfold V
      rw [Law.E_picks _ (fun _ x => (m x).tv (n x))]
      have ht := sum_le_sum (s := univ) (fun j _ =>
        (le_add_of_nonneg_left (Law.tv_range _ _).1).trans (he j))
      simpa only [sum_const,card_univ,nsmul_eq_mul] using ht
    have h₂ : |V.E (F n) - U.E (F n)| ≤ 2*B*(c*R) := by
      apply le_trans (V.bounded_diff U hb (F n) fun _ => hf _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (Law.tv_tensor _ _)
      have ht := sum_le_sum (s := univ) (fun j _ =>
        (le_add_of_nonneg_right (Law.E_nonneg _ fun _ => (Law.tv_range _ _).1)).trans (he j))
      simpa only [sum_const,card_univ,nsmul_eq_mul] using ht
    unfold assemble
    rw [← Law.tensor_map _ (fun _ => m),← Law.tensor_map _ (fun _ => n)]
    refine ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans ?_
    change _ ≤ (B+(L+2*B)*c)*R
    linarith only [mul_nonneg hb hr]

namespace Request
variable [Fintype Y] (D : T.Request J Y)

theorem weighted (f : Y → T.P.I) (ψ : T.Test) (q p : J → T.Msg) :
    |D.Z q * ψ.eval ((D.predict q).map f) - D.Z p * ψ.eval ((D.predict p).map f)| ≤
      (4*ψ.lip+2)*D.bound * ∑ i, (q i).tv (p i) := by
  let F (A : Law (Y × (J → T.P.I))) := ψ.eval ((A.map Prod.fst).map f)
  have H := tilt_test (zero_le_one.trans D.one_le) ψ.nn D.check_range
    (D.prior.prod (Law.tensor q)) (D.prior.prod (Law.tensor p)) F (fun _ => ψ.bound _)
    (fun P Q => (ψ.diff _ _).trans (mul_le_mul_of_nonneg_left
      ((Law.tv_map _ _ f).trans (Law.tv_map _ _ Prod.fst)) ψ.nn))
  simp only [F,D.independent,D.forecast] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (add_nonneg (mul_nonneg (by norm_num) ψ.nn) (by norm_num)) (zero_le_one.trans D.one_le)))
  have ht := D.prior.tv_prod D.prior (Law.tensor q) (Law.tensor p)
  rw [Law.tv_self,zero_add] at ht
  exact ht.trans (Law.tv_tensor q p)

theorem smooth (f : Y → T.P.I) (ψ : T.Test) :
    T.Smooth (fun Q => D.update Q f ψ.eval) := by
  have hn := zero_le_one.trans D.one_le
  refine tensor_smooth D.kind (fun q => D.Z q * ψ.eval ((D.predict q).map f)) hn
    (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) ψ.nn) (by norm_num)) hn) ?_ (D.weighted f ψ)
  intro q
  rw [abs_mul,abs_of_nonneg (D.Z_nn _)]
  exact (mul_le_of_le_one_right (D.Z_nn _) (ψ.bound _)).trans (D.Z_range q).2

end Request

end Template
end ThreeSat.Model
