module
public import ThreeSat.Model.Dependence
import all ThreeSat.Model.Dependence
@[expose] public section


/-! Continuity of the deletion cost under joint changes of the
profile and the requested tuple. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity
variable {Ω G I O J Z ι : Type*}

theorem conditional_cap {P : Law Ω} {g : Ω → G} {i : Ω → I} {U : G → Law I} {B : ℝ}
    (h : ∀ y j, (P.map fun x => (g x,i x)).atom (y,j) ≤
      (P.map g).atom y * (B * (U y).atom j)) :
    Capped (P.map g) (posterior P g i) U B := by
  intro y hy j
  apply le_of_mul_le_mul_left _ hy
  rw [posterior,Law.fiber_map]
  exact h y j

theorem transport_cap {P : Law (Vec ι × J)} {L : Vec ι → Law O}
    {M : Vec ι → J → O → Law I} {g : O → G} {z : J → Z} {U : G × Z → Law I} {B : ℝ}
    (h : ∀ q, 0 < P.atom q → ∀ w, 0 < (L q.1).atom w →
      Cap (M q.1 q.2 w) (U (g w,z q.2)) B) :
    Capped ((transport P L M).map (Sample.view g z))
      (posterior (transport P L M) (Sample.view g z) Sample.item) U B := by
  apply conditional_cap
  intro y j
  simp only [transport,Sample.view,Sample.item,Law.atom,Law.mass,Law.E_map,Law.E_bind,
    Law.E_joint,Prod.mk.injEq,ind_and,Law.E_scale,Law.E_const]
  rw [← Law.E_mul]
  apply Law.E_mono_pos
  intro q hq
  rw [← Law.E_mul]
  apply Law.E_mono_pos
  intro w hw
  by_cases hh : (g w,z q.2) = y
  · subst y
    simpa [Law.atom,Law.mass] using h q hq w hw j
  · simp [hh]

theorem charge_limit {P : ℕ → Law Ω} {g : Ω → G} {i : Ω → I}
    {Q : ℕ → Law G} {K : ℕ → G → Law I} {U : G → Law I} {B : ℝ}
    (hb : 1 ≤ B)
    (hp : ∀ᶠ n in atTop, Capped ((P n).map g) (posterior (P n) g i) U B)
    (hq : ∀ᶠ n in atTop, Capped (Q n) (K n) U B)
    (ht : Tendsto (fun n => ((P n).map (fun x => (g x,i x))).tv ((Q n).joint (K n)))
      atTop (𝓝 0)) :
    Tendsto (fun n => charge (P n) g i U - average (Q n) (K n) U) atTop (𝓝 0) := by
  apply clip_limit ht
  intro τ hτ hτ'
  refine ⟨2*(log B-log τ),?_⟩
  filter_upwards [hp,hq] with n hn hm
  have H := hn.continuity hm hτ hτ' hb
  rw [join_post] at H
  exact H

theorem transport_limit [Fintype ι] [Fintype J] {W : Window ι}
    {P : ℕ → Law (Vec ι × J)} {Q : Law J} {k : ℕ → J → Vec ι → ℝ}
    {b : ℕ → ℝ} {a : ℝ} (h : W.Bias P k b Q a) (d : J → Vec ι)
    (L : ℕ → Vec ι → Law O) (M : Vec ι → J → O → Law I) :
    Tendsto (fun n =>
      (transport ((P n).map (shift d)) (L n) M).tv
        (transport ((W.cut n).prod Q) (L n) M)) atTop (𝓝 0) := by
  have H := ((h.shifted d).plus W.cut_tv).lim
  refine squeeze_zero_norm' ?_ H
  filter_upwards with n
  rw [Real.norm_eq_abs,abs_of_nonneg (Law.tv_range _ _).1]
  refine (transport_tv _ _ _ _).trans ((Law.tv_triangle _ ((W.weights n).prod Q) _).trans
    (add_le_add_right ?_ _))
  exact le_trans (Law.tv_prod _ _ _ _) (by rw [Law.tv_self,add_zero])

theorem tv_observed {P Q : ℕ → Law Ω} (h : Tendsto (fun b => (P b).tv (Q b)) atTop (𝓝 0))
    (f : ℕ → Ω → G) :
    Tendsto (fun b => ((P b).map (f b)).tv ((Q b).map (f b))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ h
  filter_upwards with b
  rw [Real.norm_eq_abs,abs_of_nonneg (Law.tv_range _ _).1]
  exact Law.tv_map _ _ _

end ThreeSat.Model
