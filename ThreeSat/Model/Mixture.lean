module
public import ThreeSat.Model.Expose
import all ThreeSat.Model.Expose
@[expose] public section

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)

open ThreeSat.Cavity

variable {Z Y M I : Type} {W : Window T.C} {ε : ℝ} {a : ℝ}

def withMark (W : Window T.C) (b : ℕ) (Q : Law M)
    (K : M → T.Record → Law I) :=
  Q.bind fun m => ((T.sample W b).joint (K m)).map (Prod.mk m)

theorem mixture_eq (W : Window T.C) (b : ℕ) (Q : Law M) (K : M → T.Record → Law I)
    (K' : T.Profile → M → T.Record → Law I)
    (he : ∀ x m z, z.1 = x → K' x m z = K m z) :
    transport ((W.cut b).prod Q) (T.record (T.pins b)) K' = T.withMark W b Q K := by
  apply Law.ext
  intro f
  have hx (x m p) : K' x m (x,p) = K m (x,p) := he _ _ _ rfl
  simp only [transport,withMark,sample,record,Law.E_bind,Law.E_prod,Law.E_map,
    Law.E_joint,hx]
  rw [Law.E_comm]

variable {T}

theorem mixed_limit [Fintype M] {P : ℕ → Law (T.Profile × M)} {Q : Law M}
    {k : ℕ → M → T.Profile → ℝ} {b : ℕ → ℝ}
    (h : W.Bias P k b Q a) (d : M → T.Profile) (K : M → T.Record → Law I)
    (K' : T.Profile → M → T.Record → Law I)
    (he : ∀ x m z, z.1 = x → K' x m z = K m z) :
    Tendsto (fun n =>
      (transport ((P n).map (shift d)) (T.record (T.pins n)) K').tv
        (T.withMark W n Q K)) atTop (𝓝 0) := by
  have H := transport_limit h d (fun n => T.record (T.pins n)) K'
  simp_rw [T.mixture_eq W _ Q K K' he] at H
  exact H

theorem moved_cap [Fintype M] {P : ℕ → Law (T.Profile × M)}
    (d : M → T.Profile) (K : M → T.Record → Law I)
    (K' : T.Profile → M → T.Record → Law I)
    (he : ∀ x m z, z.1 = x → K' x m z = K m z)
    (f : M → Z) (U : T.Public × Z → Law I) {B : ℝ}
    (h : ∀ᶠ b in atTop, ∀ x : T.Profile × M, 0 < (P b).atom x → W.keep b x.1)
    (hk : ∀ m, ∀ᶠ b in atTop, ∀ x, W.keep b x →
      ∀ z, 0 < (T.record (T.pins b) (move (d m) x)).atom z →
      Cap (K m z) (U (T.showAll z,f m)) B) :
    ∀ᶠ b in atTop, let L := transport ((P b).map (shift d)) (T.record (T.pins b)) K'
      Capped (L.map (Sample.view T.showAll f))
        (Cavity.posterior L (Sample.view T.showAll f) Sample.item) U B := by
  apply cap_moved h
  filter_upwards [eventually_all.mpr hk] with b hb m x hx z hz
  have he' : z.1 = move (d m) x := by
    obtain ⟨p,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hz
    rfl
  rw [he _ _ _ he']
  exact hb _ _ hx _ hz

theorem charge_weight {p x y : ℕ → ℝ} {c B : ℝ}
    (hp : Tendsto p atTop (𝓝 c)) (hx : Tendsto (fun b => x b - y b) atTop (𝓝 0))
    (hy : ∀ᶠ b in atTop, |y b| ≤ B) :
    Tendsto (fun b => p b*x b - c*y b) atTop (𝓝 0) := by
  have h₁ := hp.mul hx
  have h₂ : Tendsto (fun b => (p b - c)*y b) atTop (𝓝 0) := by
    have H := (tendsto_sub_nhds_zero_iff.mpr hp).abs.mul_const B
    rw [abs_zero,zero_mul] at H
    refine squeeze_zero_norm' ?_ H
    filter_upwards [hy] with b hb
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have he := h₁.add h₂
  rw [mul_zero,add_zero] at he
  exact he.congr (fun _ => by ring)


end Template
end ThreeSat.Model
