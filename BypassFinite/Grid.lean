module
public import BypassFinite.Height
import all BypassFinite.Height
@[expose] public section


/-! A one-dimensional certificate. The grid scale is the sixth power of
its mesh denominator, so the input for every first power is exact.
Each higher dyadic power is rounded upward once per squaring. -/
open Set Finset
namespace BypassFinite.Grid

def scale : ℕ := 1024^6
def up (x : ℕ) : ℕ := (x*x+scale-1)/scale

def power (i : ℕ) : ℕ → ℕ
  | 0 => scale - i^6
  | k+1 => up (power i k)

def total (i : ℕ) (ps : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total i ps k + ps k * (scale-power i k)

def cap (i r b : ℕ) : Bool :=
  let g := (i+1)^3
  let m := 1024^4+1024^2*i^2+i^4
  Nat.ble (g * (m * (10^6 * scale)))
    ((1024^3 + g) * (r*1000*(3*i^4)*scale + b*m))

def check (ps : ℕ → ℕ) (r d a i : ℕ) : Bool :=
  cap i r (a*1000*scale) && cap i r (d*scale + total i ps 20)

def all (ps : ℕ → ℕ) (r d a : ℕ) : Bool :=
  (List.range 1024).all (check ps r d a)

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem up_le {x : ℕ} (h : x ≤ scale) : up x ≤ scale :=
  (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul h h) scale) 1)).trans
    (by decide : (scale*scale + scale - 1)/scale ≤ scale)

theorem rounded (x : ℕ) : x*x ≤ up x * scale := by
  rw [up,Nat.mul_comm _ scale]
  have hm := Nat.mod_add_div (x*x+scale-1) scale
  have hh := Nat.mod_lt (x*x+scale-1) (show 0 < scale by decide)
  omega

theorem power_le (i k : ℕ) : power i k ≤ scale := by
  induction k with
  | zero => exact Nat.sub_le _ _
  | succ k ih => exact up_le ih

theorem power_upper {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    {i : ℕ} (hi : i < 1024) (hl : (i:ℝ) ≤ z * 1024) (k : ℕ) :
    (1-z^6)^(2^k) * (scale:ℝ) ≤ (power i k:ℝ) := by
  induction k with
  | zero =>
    have he : i^6 ≤ scale := Nat.pow_le_pow_left hi.le _
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg i) hl 6
    rw [power,Nat.cast_sub he,Nat.cast_pow,pow_zero,pow_one]
    norm_num only [scale,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [hh]
  | succ k ih =>
    have hx : 0 ≤ 1-z^6 := sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2)
    have h₀ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx _) scale_pos.le) ih 2
    have h₁ : (power i k:ℝ)*(power i k:ℝ) ≤ (power i (k+1):ℝ)*scale := by
      exact_mod_cast rounded (power i k)
    rw [pow_succ 2 k,pow_mul]
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    linarith only [h₀,h₁]

theorem total_sum (i : ℕ) (ps : ℕ → ℕ) (n : ℕ) :
    total i ps n = ∑ k ∈ range n, ps k * (scale-power i k) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,sum_range_succ,ih]

theorem total_le {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    {i : ℕ} (hi : i < 1024) (hl : (i:ℝ) ≤ z * 1024) (y : ℕ) (ps : ℕ → ℕ) :
    (total i ps 20 : ℝ) / (10^6*(scale:ℝ)) ≤ (proposal y ps).block (1-z^6) := by
  rw [total_sum,Nat.cast_sum,Finset.sum_div,Plan.block]
  apply sum_le_sum
  intro k _
  have hx := power_upper hz hi hl k
  have hc : (scale:ℝ)-(power i k:ℝ) ≤ (1-(1-z^6)^(2^k))*(scale:ℝ) := by linarith only [hx]
  have hh := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (ps k))
  have hs := scale_pos
  rw [Nat.cast_mul,Nat.cast_sub (power_le _ _),div_le_iff₀ (by positivity)]
  dsimp only [proposal]
  linarith only [hh]

theorem gain_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : gain x ≤ gain y := by
  have hy := hx.trans h
  rw [gain,gain,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ hx h 3]

theorem benefit_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    benefitRatio x ≤ benefitRatio y := by
  rw [benefitRatio,benefitRatio,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2)
    (show 0 ≤ x^2*y^2 by positivity)
  linarith only [pow_le_pow_left₀ hx h 4,he]

theorem cap_sound {i r b : ℕ} (hc : cap i r b = true) :
    gain (((i:ℝ)+1)/1024) ≤
      (r:ℝ)/1000 * benefitRatio ((i:ℝ)/1024) + (b:ℝ)/(10^6*(scale:ℝ)) := by
  simp only [cap,Nat.ble_eq] at hc
  have he : ((i:ℝ)+1)^3*((1024^4+1024^2*(i:ℝ)^2+(i:ℝ)^4)*(10^6*(scale:ℝ))) ≤
      (1024^3+((i:ℝ)+1)^3)*((r:ℝ)*1000*(3*(i:ℝ)^4)*scale+
        (b:ℝ)*(1024^4+1024^2*(i:ℝ)^2+(i:ℝ)^4)) := by exact_mod_cast hc
  have h₁ : gain (((i:ℝ)+1)/1024) = ((i:ℝ)+1)^3/(1024^3+((i:ℝ)+1)^3) := by
    unfold gain
    field_simp
  have h₂ : benefitRatio ((i:ℝ)/1024) =
      3*(i:ℝ)^4/(1024^4+1024^2*(i:ℝ)^2+(i:ℝ)^4) := by
    unfold benefitRatio
    field_simp
  have hs := scale_pos
  rw [h₁,h₂]
  field_simp
  linarith only [he]

theorem in_cell {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    ∃ i : ℕ, i < 1024 ∧ (i:ℝ) ≤ z*1024 ∧ z*1024 ≤ (i:ℝ)+1 := by
  rcases hz.2.eq_or_lt with h|h
  · exact ⟨1023,by decide,by norm_num [h],by norm_num [h]⟩
  have hv := mul_nonneg hz.1 (by norm_num : (0:ℝ) ≤ 1024)
  refine ⟨⌊z*1024⌋₊,(Nat.floor_lt hv).mpr ?_,Nat.floor_le hv,(Nat.lt_floor_add_one _).le⟩
  norm_num
  linarith only [h]

theorem sound (y : ℕ) {ps : ℕ → ℕ} {r d a : ℕ} (h : all ps r d a = true) :
    (proposal y ps).Scalar ((r:ℝ)/1000) ((d:ℝ)/10^6) ((a:ℝ)/1000) := by
  intro z hz
  obtain ⟨i,hi,hl,hr⟩ := in_cell hz
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  have hh := gain_mono hz.1 ((le_div_iff₀ (by norm_num : (0:ℝ) < 1024)).mpr hr)
  have he := mul_le_mul_of_nonneg_left
    (benefit_mono (by positivity : 0 ≤ (i:ℝ)/1024)
      ((div_le_iff₀ (by norm_num : (0:ℝ) < 1024)).mpr hl))
    (show 0 ≤ (r:ℝ)/1000 by positivity)
  have hs := scale_pos
  constructor
  · have hu := cap_sound ha
    rw [show (↑(a*1000*scale):ℝ)/(10^6*(scale:ℝ)) = (a:ℝ)/1000 by
      push_cast; field_simp; ring] at hu
    linarith only [hu,hh,he]
  · have hu := cap_sound hb
    rw [show (↑(d*scale+total i ps 20):ℝ)/(10^6*(scale:ℝ)) =
        (d:ℝ)/10^6+(total i ps 20:ℝ)/(10^6*(scale:ℝ)) by
      push_cast; field_simp] at hu
    linarith only [hu,hh,he,total_le hz hi hl y ps]

#print axioms sound
end BypassFinite.Grid
