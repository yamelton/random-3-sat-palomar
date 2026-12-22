module
public import ThreeSat.Reference.Gap
import all ThreeSat.Reference.Gap
public import ThreeSat.Reference.GapData
import all ThreeSat.Reference.GapData
public import ThreeSat.Reference.Value
import all ThreeSat.Reference.Value
@[expose] public section


/-! All updated moments, at once. Rounding the outgoing ratio down
costs at most the grid step divided by its gap. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability

theorem root_le {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    root a b ≤ 1-b := by
  have hh : a ≤ Stability.norm a b := by
    unfold Stability.norm
    linarith only [mul_le_of_le_one_left hb.1.le ha.2]
  rw [root,div_le_iff₀ (ha.1.trans_le hh),mul_comm]
  exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb.2)

variable {Q : Rule} {p q : Point}

theorem node_bounds (h : Good Q) (hp : p ∈ Q) : 0 < p.1 ∧ p.1 ≤ den := by
  have hh := h.loc hp
  have hd : (0:ℝ) < den := by exact_mod_cast den_pos
  exact ⟨Int.cast_pos.mp ((div_pos_iff_of_pos_right hd).mp hh.1),
    Int.cast_le.mp ((div_le_one hd).mp hh.2)⟩

theorem round_step {a b s : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 < s) :
    let u := (a:ℝ)/(a+b:ℤ)
    let v := 1-((s-s*a/(a+b):ℤ):ℝ)/s
    v ∈ Ico (0:ℝ) 1 ∧ |u-v| ≤ 1/s := by
  have hp := add_pos_of_nonneg_of_pos ha hb
  have hh : (0:ℝ)<s := by exact_mod_cast hs
  have hw : (0:ℝ)<(a+b:ℤ) := by exact_mod_cast hp
  have ht := Int.ediv_mul_le (s*a) hp.ne'
  have hu : s*a/(a+b) < s := by
    apply lt_of_mul_lt_mul_right _ hp.le
    exact ht.trans_lt (mul_lt_mul_of_pos_left (by omega) hs)
  dsimp only
  rw [Int.cast_sub,sub_div,div_self hh.ne',sub_sub_cancel]
  refine ⟨⟨div_nonneg (by exact_mod_cast Int.ediv_nonneg (mul_nonneg hs.le ha) hp.le) hh.le,
    (div_lt_one hh).mpr (by exact_mod_cast hu)⟩,?_⟩
  have he := ediv_bound (s*a) (a+b) hp
  rw [Int.cast_mul] at he
  rw [sub_div' hh.ne',abs_div,abs_of_pos hh,mul_comm _ (s:ℝ),← mul_div_assoc]
  exact div_le_div_of_nonneg_right he hh.le

theorem round_power (h : Good Q) (hp : p ∈ Q) (hq : q ∈ Q) (n : ℕ) :
    |root (location p) (location q)^n - gapMoment n (approxGap (location p) (location q))|
      ≤ 1/10^20 := by
  obtain ⟨a,b⟩ := node_bounds h hp
  obtain ⟨c,d⟩ := node_bounds h hq
  have hh := round_step (mul_nonneg a.le (sub_nonneg.mpr d)) (mul_pos den_pos c) square_pos
  have hd : (0:ℝ)<den := by exact_mod_cast den_pos
  have hi : root (location p) (location q) =
      ((p.1*(den-q.1):ℤ):ℝ)/(p.1*(den-q.1)+den*q.1:ℤ) := by
    unfold location root Stability.norm
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul]
    rw [show (p.1:ℝ)/den*(1-q.1/den) = p.1*(den-(q.1:ℝ))/(den*den) by field_simp,
        show (p.1:ℝ)/den+q.1/den-p.1/den*(q.1/den) =
          (p.1*(den-(q.1:ℝ))+den*q.1)/(den*den) by field_simp; ring]
    exact div_div_div_cancel_right₀ (mul_pos hd hd).ne' _ _
  have he : approxGap (location p) (location q) =
      ((square-square*(p.1*(den-q.1))/(p.1*(den-q.1)+den*q.1):ℤ):ℝ)/square := by
    rw [location,location,approxGap,node_at,node_at]; rfl
  rw [gapMoment,he]
  apply power_gap _ _ (legal_root (h.loc hp) (h.loc hq)).first hh.1 (by norm_num)
  refine le_trans (b:=(1:ℝ)/square) (by rw [hi]; exact hh.2) ?_
  have hl := (h.2 q hq).1.trans (le_sub_comm.mp (root_le (h.loc hp) (h.loc hq)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num))
  norm_num [square]

theorem reverse_mom (n : ℕ) : average square outRule (·^n) =
    average square gapRule (gapMoment n) := by
  have hp : (0:ℝ) < square := by exact_mod_cast square_pos
  unfold outRule reverseGap Propagation.average
  simp only [mass,eval,gapMoment,List.map_map,Function.comp_def,Int.cast_sub,sub_div,
    div_self hp.ne']

theorem out_mass : mass outRule = mass coarse ^ 2 := by
  rw [← gap_mass]
  simp [mass,outRule,reverseGap,Function.comp_def]

theorem out_pos : 0 < mass outRule := by
  rw [out_mass]; exact pow_pos coarse_good.1 _

theorem rounded_moment {μ : Measure Msg} [IsProbabilityMeasure μ]
    (hr : Realizes μ atoms) (n : ℕ) :
    |moment (output (field μ)) n-average square outRule (·^n)| ≤ 1/10^17 := by
  have ha := moment_error coarse_good (coarse_accurate hr) (by norm_num) n
  let f := gapMoment n
  have hb : |twice coarse (fun x y => root x y^n) -
      average square (Residual.gaps den square coarse) f| ≤ 1/10^20 := by
    rw [gap_eval]
    exact average_close coarse_good fun _ hp =>
      average_close coarse_good fun _ hq => round_power coarse_good hp hq n
  have hc := check_bound square_pos (Fast.test gap_check) (gap_test n)
  have he : (8:ℝ)*10^47 ≤ mass coarse := by exact_mod_cast coarse_mass
  have hm : (0:ℝ) < mass coarse := by linarith
  have hd : |average square (Residual.gaps den square coarse) f -
      average square gapRule f| ≤ 2/10^20 := by
    rw [Propagation.average,Propagation.average,gap_mass_eq,gap_mass,← sub_div,abs_div,
      Int.cast_pow,abs_of_pos (pow_pos hm 2),div_le_iff₀ (pow_pos hm 2)]
    refine hc.trans ?_
    have hl := pow_le_pow_left₀ (by positivity) he 2
    push_cast
    linarith
  rw [reverse_mom]
  exact (abs_sub_le _ _ _).trans ((add_le_add ha ((abs_sub_le _ _ _).trans
    (add_le_add hb hd))).trans (by norm_num))

end ThreeSat.Reference
