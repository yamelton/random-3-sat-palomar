module
public import ThreeSat.Scale.Asymptotic
import all ThreeSat.Scale.Asymptotic
public import ThreeSat.Cavity.Increment
import all ThreeSat.Cavity.Increment
@[expose] public section


/-! Uniform continuity of the profile mutual information. The public
alphabet is arbitrary and can grow much faster than the profile space. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale
variable {ι J G : Type*} [Fintype ι]

def boxed (m : ℕ) (Q : Law (Vec ι)) := ∀ x, 0 < Q.atom x → ∀ i, x i ≤ m^8

theorem boxed.card {m : ℕ} (hm : 2 ≤ m) {Q : Law (Vec ι)} (h : boxed m Q) :
    Q.support.card ≤ m^(9*Fintype.card ι) := by
  let s := Fintype.piFinset (fun _ : ι => range (m^9))
  have hs : Q.support ⊆ s := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr ((h x ((Q.mem _).mp hx) i).trans_lt
      (pow_lt_pow_right₀ (by omega) (by decide)))
  exact (card_le_card hs).trans_eq (by simp [s,Fintype.card_piFinset,pow_mul])

theorem mix_diff {P Q : ℕ → Law (Vec ι)}
    (hp : ∀ᶠ m in atTop, boxed m (P m)) (hq : ∀ᶠ m in atTop, boxed m (Q m))
    (h : Near atTop amp (fun m => (P m).tv (Q m)) 0)
    (K : ℕ → Vec ι → Law G) :
    Tendsto (fun m => ((P m).joint (K m)).MI Prod.fst Prod.snd -
      ((Q m).joint (K m)).MI Prod.fst Prod.snd) atTop (𝓝 0) := by
  let d := 9 * Fintype.card ι
  have H := (clock_top.const_div_atTop 2).add (h.zero_rate.const_mul (4*((d+1:ℕ):ℝ)))
  rw [mul_zero,add_zero] at H
  apply squeeze_zero_norm' _ H
  filter_upwards [hp,hq,eventually_ge_atTop (2:ℕ)] with m h₁ h₂ hm
  let τ := ((m:ℝ)^(d+1))⁻¹
  have hn : (1:ℝ) ≤ m := by exact_mod_cast show 1 ≤ m by omega
  have hn' : 0 < (m:ℝ) := by linarith
  have ht : 0 < τ := by unfold τ; positivity
  have hu : τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn)
  have he : (((P m).support.card:ℝ) + (Q m).support.card) * τ ≤ 2/(m:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add
      (show ((P m).support.card:ℝ) ≤ (m:ℝ)^d by exact_mod_cast h₁.card hm)
      (show ((Q m).support.card:ℝ) ≤ (m:ℝ)^d by exact_mod_cast h₂.card hm)) ht.le).trans_eq ?_
    unfold τ
    rw [pow_succ]
    field_simp
    ring
  have hc : 4*(-log τ)*(P m).tv (Q m) = 4*((d+1:ℕ):ℝ)*(amp m*(P m).tv (Q m)) := by
    rw [show log τ = -(((d+1:ℕ):ℝ) * log m) by rw [show τ = _ from rfl,log_inv,log_pow],amp]
    ring
  have hb := add_le_add he hc.le
  have h₃ := (P m).mix_entropy (K m) (Q m) ht hu
  have h₄ := (Q m).mix_entropy (K m) (P m) ht hu
  rw [Law.tv_comm (Q m),add_comm ((Q m).support.card:ℝ)] at h₄
  rw [Real.norm_eq_abs,abs_le,neg_le,neg_sub]
  exact ⟨h₄.trans hb,h₃.trans hb⟩

namespace Window
variable (W : Window ι) [Fintype J] {B : ℕ → Law (Vec ι × J)}
    {k : ℕ → J → Vec ι → ℝ} {a : ℝ} {b : ℕ → ℝ} {Q : Law J}

structure Bias (B : ℕ → Law (Vec ι × J)) (k : ℕ → J → Vec ι → ℝ)
    (b : ℕ → ℝ) (Q : Law J) (a : ℝ) : Prop where
  active : 0 < a
  represents : ∀ᶠ m in atTop, Represents (W.weights m) (B m) (k m) (b m)
  close : ∀ j, W.close (fun m => k m j) (a * Q.atom j)

variable {W}

theorem Bias.size (H : W.Bias B k b Q a) : Near atTop amp (fun m => b m / W.N m) a := by
  have ht := Near.sum univ (fun j (_ : j ∈ (univ : Finset J)) => W.mean (H.close j))
  have hq : ∑ j, Q.atom j = 1 := by simpa using (Q.E_full (fun _ => 1)).symm
  rw [← mul_sum,hq,mul_one] at ht
  apply ht.cong
  filter_upwards [H.represents] with m hm
  rw [hm.norm,Law.E_sum,sum_div]

theorem Bias.positive (H : W.Bias B k b Q a) : ∀ᶠ m in atTop, 0 < b m := by
  filter_upwards [H.size.lim.eventually (lt_mem_nhds H.active),
    W.size.top.eventually (eventually_gt_atTop 0)] with m hm hn
  simpa only [zero_mul] using (lt_div_iff₀ hn).mp hm

theorem Bias.independent (H : W.Bias B k b Q a) :
    Near atTop amp (fun m => (B m).tv ((W.weights m).prod Q)) 0 := by
  have ht := Near.total univ (fun j (_ : j ∈ (univ : Finset J)) => W.deviation (H.close j))
  have h₀ := (ht.scale 2).div H.size H.active.ne'
  rw [zero_div] at h₀
  apply h₀.clip (Eventually.of_forall fun _ => (Law.tv_range _ _).1)
  filter_upwards [H.represents,H.positive,W.size.top.eventually (eventually_gt_atTop 0)]
    with m hm hb hn
  rw [le_div_iff₀ (div_pos hb hn),mul_comm]
  have hw := div_le_div_of_nonneg_right (hm.tv Q (W.N m * a)) hn.le
  rw [div_mul_eq_mul_div]
  refine hw.trans_eq ?_
  rw [mul_div_assoc,sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Law.E_div]
  apply Law.E_congr
  intro x
  rw [← abs_of_pos hn] -- convert the divisor inside the norm
  rw [← abs_div,abs_of_pos hn]
  congr 1
  field_simp

theorem Bias.shifted (H : W.Bias B k b Q a) (d : J → Vec ι) :
    Near atTop amp (fun m => ((B m).map (Scale.shift d)).tv ((W.weights m).prod Q)) 0 := by
  have ht := Near.total univ (fun j (_ : j ∈ (univ : Finset J)) => (W.shift (d j)).scale (Q.atom j))
  apply (H.independent.plus ht).clip (Eventually.of_forall fun _ => (Law.tv_range _ _).1)
  exact Eventually.of_forall fun m =>
    (shift_tv (B := B m) (P := W.weights m) (Q := Q) le_rfl d).trans_eq
      (by rw [Q.E_full])

theorem Bias.tv (H : W.Bias B k b Q a) (d : J → Vec ι) :
    Near atTop amp (fun m => ((B m).map Prod.fst).tv ((B m).map fun z => move (d z.2) z.1)) 0 := by
  apply (H.independent.plus (H.shifted d)).clip (Eventually.of_forall fun _ => (Law.tv_range _ _).1)
  refine Eventually.of_forall fun m => ?_
  have h₁ := (B m).tv_map ((W.weights m).prod Q) Prod.fst
  have h₂ := ((B m).map (Scale.shift d)).tv_map ((W.weights m).prod Q) Prod.fst
  rw [Law.prod_fst] at h₁ h₂
  rw [Law.tv_comm] at h₂
  exact (Law.tv_triangle _ (W.weights m) _).trans (add_le_add h₁ h₂)

end Window
end ThreeSat.Scale
