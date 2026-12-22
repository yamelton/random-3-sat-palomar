module
public import ThreeSat.Channel.Weak
import all ThreeSat.Channel.Weak
@[expose] public section


/-! Continuity of the Bethe cost in posterior arrays, including zero densities. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Channel

variable {T : Template} 

variable {α : Type} {l : Filter α} {U V W : α → T.Array}

variable {J Y : Type} [Fintype J] [Fintype Y]

theorem Z_diff (D : T.Request J Y) (q p : J → T.Msg) :
    |D.Z q - D.Z p| ≤ (2*D.bound) * ∑ i, (q i).tv (p i) := by
  let ψ : T.Test := ⟨fun _ => 1,0,le_rfl,fun _ => abs_one.le,fun _ _ => by simp⟩
  simpa only [ψ,mul_zero,zero_add,mul_one] using
    D.weighted (fun _ => Classical.arbitrary _) ψ q p

theorem score_stable (D : T.Request J Y) : Stable T D.score := by
  intro ε he
  let t := min ε 1
  let L := modulus D.bound t
  let c := (Fintype.card J:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have ht := lt_min he zero_lt_one
  have hu : t ≤ 1 := min_le_right _ _
  have hL : 0 ≤ L := mod_nn D.one_le ht hu
  have hB := zero_le_one.trans D.one_le
  have hF := D.ceiling_nn
  refine ⟨(L * (2 * D.bound) + 2 * D.ceiling) * c,by positivity,?_⟩
  intro A P Q m n
  let B := Law.tensor (fun j => P (D.kind j))
  let C := Law.tensor (fun j => Q (D.kind j))
  let F (φ : A → T.Msg) (x : J → A) := D.Z (fun j => φ (x j))
  let R := T.samplingCost P Q m n
  have h₀ (j : J) := T.sampling_part P Q m n (D.kind j)
  have h₁ : |B.E (fun x => phi (F m x)) - B.E (fun x => phi (F n x))| ≤
      t + L * (2 * D.bound * (c*R)) := by
    refine (score_error B D.one_le ht hu (f := F m) (g := F n)
      (fun x _ => D.Z_range _) (fun x _ => D.Z_range _)).trans ?_
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hL
    have H := B.E_mono fun x => Z_diff D (fun j => m (x j)) (fun j => n (x j))
    rw [Law.E_scale] at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold B
    rw [Law.E_picks _ (fun _ x => (m x).tv (n x))]
    have hh := sum_le_sum (s := univ) (fun j _ =>
      (le_add_of_nonneg_left (Law.tv_range _ _).1).trans (h₀ j))
    simpa only [sum_const,card_univ,nsmul_eq_mul] using hh
  have h₂ : |B.E (fun x => phi (F n x)) - C.E (fun x => phi (F n x))| ≤
      2 * D.ceiling * (c*R) := by
    refine (B.bounded_diff C hF _ (fun x => Template.Request.phi_le D.one_le
      (D.Z_range _))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (Law.tv_tensor _ _)
    have hh := sum_le_sum (s := univ) (fun j _ =>
      (le_add_of_nonneg_right (Law.E_nonneg _ fun _ => (Law.tv_range _ _).1)).trans (h₀ j))
    simpa only [sum_const,card_univ,nsmul_eq_mul] using hh
  unfold Template.assemble Template.Request.score Template.Request.reference
  rw [← Law.tensor_map _ (fun _ => m),← Law.tensor_map _ (fun _ => n)]
  refine ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans ?_
  change _ ≤ ε + _ * c * R
  linarith only [show t ≤ ε from min_le_left _ _]

namespace Weak
variable (h : Weak T l U V)
include h
theorem reverse : Weak T.flip l (fun z => T.reverseArray (U z))
    (fun z => T.reverseArray (V z)) :=
  fun u ψ => h (!u.1,u.2) ⟨ψ.eval,ψ.lip,ψ.nn,ψ.bound,ψ.diff⟩

theorem score (D : T.Request J Y) :
    Tendsto (fun z => D.score (U z) - D.score (V z)) l (𝓝 0) :=
  h.stable (score_stable D)

theorem fees {I : Type} [Fintype I] (w : I → ℝ)
    {A : I → Type} {B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (D : (i : I) → T.Request (A i) (B i)) :
    Tendsto (fun z => (∑ i, w i * (D i).score (U z)) - (∑ i, w i * (D i).score (V z)))
      l (𝓝 0) := by
  simpa only [mul_zero,mul_sub,sum_sub_distrib,sum_const_zero] using
    tendsto_finset_sum univ (fun i _ => (h.score (D i)).const_mul (w i))

theorem delta : Tendsto (fun z => T.delta (U z) - T.delta (V z)) l (𝓝 0) := by
  have ha := h.fees T.L.mass (fun a => (T.starRequest (T.L.full a)).toRequest)
  have hb := h.reverse.fees T.R.mass (fun a => (T.flip.starRequest (T.R.full a)).toRequest)
  have he := h.fees T.P.mass (fun i => (T.pairRequest i).toRequest)
  have hh := (ha.add hb).sub he
  rw [zero_add,sub_zero] at hh
  refine hh.congr fun z => ?_
  rw [T.delta_eq,T.delta_eq]
  ring

theorem gaps (k : T.P.K) (ψ : T.Test) :
    Tendsto (fun z => T.gap 0 k ψ (U z) - T.gap 0 k ψ (V z)) l (𝓝 0) :=
  h.stable (of_smooth (T.gap_smooth _ _ _))

end Weak
end ThreeSat.Channel

