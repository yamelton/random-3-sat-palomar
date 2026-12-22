module
public import ThreeSat.Model.Volume
import all ThreeSat.Model.Volume
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template

variable (T : Template)

theorem one_less {x : T.Profile} (hx : T.room x) (i : T.P.I) (hi : 0 < T.m x i)
    (I : T.Indices) :
    |T.cost I x - T.cost I (dec (T.e i) x)| ≤ 2 * log (T.s x ×ˢ T.t x).card := by
  let y := dec (T.e i) x
  have he : T.m x = T.m y + unitCount i := by
    unfold y
    rw [dec_e]
    exact (dec_restore hi).symm
  have hf : Feasible (T.marksLaw x) (firstTags T.L.S) (secondTags T.R.S)
      (T.s x) (T.t x) (T.m y + unitCount i) := by
    rw [← he]; exact (T.fits hx).feasible
  have H := pinned_step hf (T.visible x) I T.mark
  rw [← he] at H
  have hy : T.marksLaw (dec (T.e i) x) = T.marksLaw x := by rw [marksLaw,marksLaw,dec_l,dec_r]
  have hs : T.s (dec (T.e i) x) = T.s x := by rw [s,s,dec_l]
  have ht : T.t (dec (T.e i) x) = T.t x := by rw [t,t,dec_r]
  rw [cost_eq,cost_eq,hy,hs,ht]
  exact H

theorem single {b : ℕ} (hb : T.Vmax ≤ b) (hb' : 0 < b) {x : T.Profile}
    (hx : T.fitsBox b x) (h : T.slack x) (i : T.P.I) (I : T.Indices) :
    |Δ (T.e i) (T.H I b) x| ≤ 36 * amp b := by
  have hd : T.fitsBox b (dec (T.e i) x) :=
    fun j => (Nat.sub_le _ _).trans (hx j)
  rw [Δ,H_eq _ hx h.2.1,H_eq _ hd (T.room_dec h.2.1 _)]
  refine (T.one_less h.2.1 i (h.1 _) _).trans ?_
  have hw : (T.s x).card + (T.t x).card ≤ b^9 :=
    (T.volume hx).trans ((Nat.mul_le_mul_left _ hb).trans_eq (pow_succ b 8).symm)
  have he : (T.s x ×ˢ T.t x).card ≤ b^18 := by
    rw [card_product,show 18 = 9+9 from rfl,pow_add]
    exact Nat.mul_le_mul ((Nat.le_add_right _ _).trans hw) ((Nat.le_add_left _ _).trans hw)
  have hp := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb')
  rcases Nat.eq_zero_or_pos (T.s x ×ˢ T.t x).card with hz|hz
  · rw [hz,Nat.cast_zero,Real.log_zero,mul_zero,amp]
    positivity
  have hv := log_nat_mono hz he
  rw [Nat.cast_pow,log_pow] at hv
  unfold amp
  norm_num at hv ⊢
  linarith only [hv]

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)

theorem inside (W : Window T.C) : ∀ᶠ z in W.region, T.fitsBox z.1 z.2 := by
  change ∀ᶠ z in W.region, ∀ i, z.2 i ≤ z.1^8
  rw [eventually_all]
  intro i
  filter_upwards [(W.fast i).lim.eventually (gt_mem_nhds (W.active i).2),
    W.sizes.top.eventually (eventually_gt_atTop 0)] with z hz ht
  have H := (div_lt_one ht).mp hz
  exact_mod_cast H.le.trans (W.Nhi z.1)

theorem inside_move (W : Window T.C) (u : T.Profile) :
    ∀ᶠ z in W.region, T.fitsBox z.1 (move u z.2) :=
  (inside W).mono fun _ hz i => (Nat.sub_le _ _).trans (hz i)

include h
theorem tame (I : ℕ → T.Indices) (i : T.P.I) :
    W.tame (fun b => T.H (I b) b) (T.e i) := by
  refine ⟨36,by norm_num,fun u => ?_⟩
  filter_upwards [(h.scales.moved u).slack,inside_move W u,
    W.left.eventually (eventually_ge_atTop T.Vmax),W.left.eventually (eventually_gt_atTop 0)]
    with z hz hx hb hb'
  exact T.single hb hb' hx hz i _

end Runs
end Template
end ThreeSat.Model
