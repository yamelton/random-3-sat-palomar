module
public import SatProfile
import all SatProfile
public import ThreeSat.Profile.Equal
import all ThreeSat.Profile.Equal
@[expose] public section


/-! Rounding the two expressions upward with integer arithmetic. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Profile

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Polarized


theorem precision : (unitCost:ℝ) = 1000000 := by norm_num [unitCost]
theorem positive : 0 < (unitCost:ℝ) := by rw [precision]; norm_num

theorem ceiling {a b d : ℤ} (hd : 0 < (d:ℝ)) (j : ℕ) :
    (a:ℝ)/d*((b:ℝ)/d)^j ≤ (ceilingCost a b d j:ℝ)/unitCost := by
  have hp : (0:ℤ) < d := by exact_mod_cast hd
  have he := Int.lt_ediv_add_one_mul_self (unitCost*a*b^j)
    (show (0:ℤ) < d^(j+1) by positivity)
  have ha : (unitCost:ℝ)*a*(b:ℝ)^j < (ceilingCost a b d j:ℝ)*(d:ℝ)^(j+1) := by
    exact_mod_cast he
  rw [le_div_iff₀ positive,div_pow,div_mul_div_comm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [pow_succ] at ha
  linarith only [ha]

variable {D A B s q : ℤ} (hd : 1 < (D:ℝ)) (ha : (A:ℝ)/D ∈ Ioc (0:ℝ) 1)
    (hb : (B:ℝ)/D ∈ Ioc (0:ℝ) 1) (hs : (s:ℝ)/20 ∈ Icc (0:ℝ) 1)

include hd ha hb hs
theorem normal_upper (j : ℕ) :
    normal ((s:ℝ)/20) ((A:ℝ)/D) ((B:ℝ)/D) j ≤ (normalCost D s A B j:ℝ)/unitCost := by
  have hp := zero_lt_one.trans hd
  let d := s*A*(D-B)+20*B*D
  have he : Stability.norm ((s:ℝ)/20*(A/D)) (B/D) = (d:ℝ)/(20*(D:ℝ)^2) := by
    unfold Stability.norm d
    push_cast; field_simp; ring
  have hf : 0 < (d:ℝ) := by
    have hu := norm_regular hs ha hb
    rw [he] at hu
    rwa [lt_div_iff₀ (by positivity),zero_mul] at hu
  have hw : (A:ℝ)/D*(B/D)/Stability.norm ((s:ℝ)/20*(A/D)) (B/D) =
      ((20*A*B:ℤ):ℝ)/d := by
    rw [he]; push_cast; field_simp
  have hu : root ((B:ℝ)/D) (s/20*(A/D)) = ((B*(20*D-s*A):ℤ):ℝ)/d := by
    rw [root,norm_comm,he]; push_cast; field_simp
  rw [normal,hw,hu]
  exact ceiling hf j

omit hs in
theorem sqrt_gap (hn : 0 ≤ q) (hl : q*q ≤ A*B) (hu : A*B ≤ (q+1)*(q+1)) :
    let x := √((A:ℝ)/D * (B/D))
    x ∈ Ioc (0:ℝ) 1 ∧ (q:ℝ)/D ≤ x ∧ x ≤ ((q:ℝ)+1)/D := by
  dsimp only
  have hp := zero_lt_one.trans hd
  have hq : (0:ℝ) ≤ q := by exact_mod_cast hn
  refine ⟨⟨sqrt_pos.mpr (mul_pos ha.1 hb.1),sqrt_le_one.mpr (mul_le_one₀ ha.2 hb.1.le hb.2)⟩,
    le_sqrt_of_sq_le ?_,sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  · rw [div_pow,div_mul_div_comm,sq (D:ℝ),sq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  rw [div_pow,div_mul_div_comm,sq (D:ℝ),sq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)

theorem shared_upper (hn : 0 ≤ q) (hl : q*q ≤ A*B) (hu : A*B ≤ (q+1)*(q+1)) (j : ℕ) :
    shared ((s:ℝ)/20) (√((A:ℝ)/D*(B/D))) j ≤ (sharedCost D s q j:ℝ)/unitCost := by
  let x := √((A:ℝ)/D*(B/D))
  let a := (s:ℝ)/20
  let d := 20*D+s*(D-(q+1))
  have hp := zero_lt_one.trans hd
  obtain ⟨hx,hh,hk⟩ := sqrt_gap hd ha hb hn hl hu
  have hq := (div_le_one hp).mp (hh.trans hx.2)
  have hs' : 0 ≤ (s:ℝ) := by linarith only [hs.1]
  have hx' : (0:ℝ) < d := by
    unfold d
    push_cast
    linarith only [hd,hs.2,mul_le_mul_of_nonneg_left hq hs']
  have he : (d:ℝ) ≤ 20*D*(1+a*(1-x)) := by
    have hw := (le_div_iff₀ hp).mp hk
    unfold d x a
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hw hs']
  have hg : 0 ≤ 1-a*x := sub_nonneg.mpr (mul_le_one₀ hs.2 hx.1.le hx.2)
  have hv : 0 < 1+a*(1-x) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1 (sub_nonneg.mpr hx.2))
  refine le_trans ?_ (ceiling (a:=20*(q+1)) (b:=20*D-s*q) hx' j)
  refine mul_le_mul ?_ (pow_le_pow_left₀ (div_nonneg hg hv.le) ?_ _)
    (pow_nonneg (div_nonneg hg hv.le) _) (by
      push_cast
      have : (0:ℝ) ≤ q := by exact_mod_cast hn
      positivity)
  · rw [div_le_div_iff₀ hv hx']
    push_cast
    have hi := (le_div_iff₀ hp).mp hk
    change x * d ≤ (20*((q:ℝ)+1))*(1+a*(1-x))
    linarith only [mul_le_mul_of_nonneg_right hi hv.le, mul_le_mul_of_nonneg_left he hx.1.le]
  rw [div_le_div_iff₀ hv hx']
  push_cast
  have hi := (div_le_iff₀ hp).mp hh
  change (1-a*x)*d ≤ (20*(D:ℝ)-s*q)*(1+a*(1-x))
  have ht : (s:ℝ)*(q:ℝ) ≤ 20*D*(a*x) := by
    unfold a x; linarith only [mul_le_mul_of_nonneg_left hi hs']
  linarith only [mul_le_mul_of_nonneg_right ht hv.le,mul_le_mul_of_nonneg_left he hg]

end
end ThreeSat.Profile
