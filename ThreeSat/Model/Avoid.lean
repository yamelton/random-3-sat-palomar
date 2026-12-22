module
public import ThreeSat.Model.Sample
import all ThreeSat.Model.Sample
@[expose] public section


/-! No particular vertex is likely to have been pinned. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


theorem hit_bound {A : Type} (P : Law A) (v : A) (n : ℕ) :
    (P.draws n).mass (fun xs => v ∈ xs) ≤ n * P.atom v := by
  induction n with
  | zero => simp [Law.draws,Law.mass]
  | succ n ih =>
    have H := P.E_mono fun x => (P.draws n).E_mono fun ys =>
      show ind (v ∈ x::ys) ≤ ind (x=v) + ind (v ∈ ys) from by
        by_cases h : x = v <;> simp [h,Ne.symm,ind_nonneg]
    rw [Law.draws,Law.mass,Law.E_bind]
    simp only [Law.E_map]
    simp only [Law.E_add,Law.E_const] at H
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact H.trans (add_le_add_right ih _)

theorem pin_hit {A : Type} (P : Law A) (v : A) (n : ℕ) [NeZero n] :
    (Pin.pins P n).mass (fun xs => v ∈ xs) ≤ n * P.atom v := by
  rw [Pin.pins,Law.mass,Law.E_bind]
  apply Law.E_le
  intro i hi
  refine (hit_bound P v i).trans (mul_le_mul_of_nonneg_right ?_ (P.atom_nn _))
  let U := Law.ofFinite (OAI.DilutedSpinGlass.FiniteLaw.uniform : OAI.DilutedSpinGlass.FiniteLaw (Fin n)) id
  obtain ⟨j,_,rfl⟩ := (U.atom_map_pos Fin.val i).mp hi
  exact_mod_cast j.isLt.le

namespace Template
variable (T : Template)

def touched (a : T.L.A) (z : T.Record) := (Sum.inl (T.last a z.1) : T.V) ∈ z.2.1

theorem single_query (v : T.V) (b : ℕ) : (T.indices b).atom v ≤ 1/((b:ℝ)^8+1) := by
  rw [indices,Law.draw_atom (T.nonempty b)]
  have hp : (0:ℝ) < (T.universeAt b).card := by exact_mod_cast (T.nonempty b).card_pos
  refine le_trans (div_le_div_of_nonneg_right (ind_le _) hp.le)
    (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
  rw [universe_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  exact le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ T.factor from by
    exact_mod_cast (show 0 < T.factor from by unfold factor; positivity))

theorem untouched (W : Window T.C) (a : T.L.A) :
    Tendsto (fun b => (T.sample W b).mass (T.touched a)) atTop (𝓝 0) := by
  have he := ((inv_power (by decide : 7 ≠ 0) 1).plus (inv_power (by decide : 8 ≠ 0) 1)).lim
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [Real.norm_eq_abs,abs_of_nonneg (Law.mass_nn _ _)]
  simp only [Law.mass,sample,record,hidden,touched,Law.E_bind,Law.E_map,Law.E_prod,Law.E_const]
  apply Law.E_le
  intro x _
  refine (pin_hit (T.indices b) (.inl (T.last a x)) (b+1)).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left (T.single_query _ _) (by positivity)).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (b:ℝ)^8)
      (le_add_of_nonneg_right zero_le_one)) (by positivity : (0:ℝ) ≤ (b:ℝ)+1))
  apply le_of_eq
  field_simp


end Template
end ThreeSat.Model
