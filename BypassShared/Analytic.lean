module
public import BypassShared.Grid
import all BypassShared.Grid
public import BypassLow.Next.Profile
import all BypassLow.Next.Profile
@[expose] public section


/-! On each mesh interval the first factor is increasing and the
power factor is decreasing. Evaluate them at their respective endpoints. -/
open Set ThreeSat
noncomputable section

namespace BypassFinite.SharedGrid
open ThreeSat.Profile (shared)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

def grid (i : ℕ) := (i:ℝ)/512
def parameter (s : ℕ) := (s:ℝ)/20
def bottom (s x : ℝ) := 1+s*(1-x)
def first (s x : ℝ) := x/bottom s x
def second (s x : ℝ) := (1-s*x)/bottom s x

theorem grid_mem {i : ℕ} (h : i≤512) : grid i ∈ Icc (0:ℝ) 1 := by
  have E : (i:ℝ)≤512 := by exact_mod_cast h
  unfold grid
  constructor
  · positivity
  · linarith

theorem par_mem {s : ℕ} (h : s≤20) : parameter s ∈ Icc (0:ℝ) 1 := by
  have E : (s:ℝ)≤20 := by exact_mod_cast h
  unfold parameter
  constructor
  · positivity
  · linarith

theorem locate {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    ∃ i<512,grid i≤z ∧ z≤grid (i+1) := by
  rcases hz.2.eq_or_lt with h|h
  · exact ⟨511,by decide,by norm_num [h,grid],by norm_num [h,grid]⟩
  let i := ⌊512*z⌋₊
  have lo : (i:ℝ)≤512*z := Nat.floor_le (mul_nonneg (by norm_num) hz.1)
  have hi : 512*z<(i:ℝ)+1 := Nat.lt_floor_add_one _
  have lt : (i:ℝ)<512 := by linarith
  refine ⟨i,by exact_mod_cast lt,?_,?_⟩
  · unfold grid; linarith
  · rw [grid,Nat.cast_add,Nat.cast_one]; linarith

theorem den_val (s : ℕ) {i : ℕ} (hi : i≤512) :
    (den s i:ℝ)=10240*bottom (parameter s) (grid i) := by
  rw [den,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hi]
  unfold bottom parameter grid
  push_cast
  ring

theorem numerator_val {s i : ℕ} (hs : s≤20) (hi : i≤512) :
    (numerator s i:ℝ)=10240*(1-parameter s*grid i) := by
  have E : s*i≤10240 := Nat.mul_le_mul hs hi
  rw [numerator,Nat.cast_sub E,Nat.cast_mul]
  unfold parameter grid
  push_cast
  ring

theorem estimate_val {s i : ℕ} (hs : s≤20) (hi : i<512) (j : ℕ) :
    (estimate s i j).val=first (parameter s) (grid (i+1))*(second (parameter s) (grid i))^j := by
  have E : ((20*(i+1):ℕ):ℝ)=10240*grid (i+1) := by
    unfold grid
    push_cast
    ring
  change (((20*(i+1))*numerator s i^j:ℕ):ℝ) / ((den s (i+1)*den s i^j:ℕ):ℝ)=_
  rw [Nat.cast_mul,E,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,den_val s hi,den_val s hi.le,
    numerator_val hs hi.le,mul_div_mul_comm,← div_pow]
  simp only [first,second,mul_div_mul_left _ _ (by norm_num : (10240:ℝ) ≠ 0)]

theorem limit_val (i j : ℕ) :
    (limit i j).val=(sharedPair j).1+(sharedPair j).2*(grid i)^2 := by
  unfold Fraction.val limit grid
  push_cast
  ring

theorem bottom_pos {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0<bottom s x :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1 (sub_nonneg.mpr hx.2))

theorem second_nonneg {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0≤ second s x :=
  div_nonneg (sub_nonneg.mpr (mul_le_one₀ hs.2 hx.1 hx.2)) (bottom_pos hs hx).le

theorem first_mono {s x y : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x≤y) :
    first s x≤first s y := by
  rw [first,first,div_le_div_iff₀ (bottom_pos hs hx) (bottom_pos hs hy)]
  unfold bottom
  nlinarith only [mul_nonneg (add_nonneg zero_le_one hs.1) (sub_nonneg.mpr h)]

theorem second_anti {s x y : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x≤y) :
    second s y≤ second s x := by
  rw [second,second,div_le_div_iff₀ (bottom_pos hs hy) (bottom_pos hs hx)]
  unfold bottom
  nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr h)]

theorem local_bound {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    {i : ℕ} (hi : i<512) (hl : grid i≤z) (hu : z≤grid (i+1))
    {s : ℕ} (hs : s≤20) (j : ℕ) :
    shared (parameter s) z j≤(estimate s i j).val := by
  have v := par_mem hs
  rw [estimate_val hs hi]
  change first (parameter s) z * second (parameter s) z ^ j ≤ _
  exact mul_le_mul (first_mono v hz (grid_mem hi) hu)
    (pow_le_pow_left₀ (second_nonneg v hz) (second_anti v (grid_mem hi.le) hz hl) j)
    (pow_nonneg (second_nonneg v hz) j)
    (div_nonneg (grid_mem hi).1 (bottom_pos v (grid_mem hi)).le)

def commonTest (j : ℕ) (z : ℝ) :=
  528*shared (parameter 17) z j+462*shared (parameter 10) z j+10*shared (parameter 0) z j

theorem uniform {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) {j : ℕ} (hj : j<5) :
    commonTest j z≤(sharedPair j).1+(sharedPair j).2*z^2 := by
  obtain ⟨i,hi,hl,hu⟩ := locate hz
  have a := local_bound hz hi hl hu (by decide : 17≤20) j
  have b := local_bound hz hi hl hu (by decide : 10≤20) j
  have c := local_bound hz hi hl hu (by decide : 0≤20) j
  have m := cell_bound hi hj
  rw [envelope,Fraction.add_val
    (((estimate_good _ _ _).scale _).add ((estimate_good _ _ _).scale _))
    ((estimate_good _ _ _).scale _),
    Fraction.add_val ((estimate_good _ _ _).scale _) ((estimate_good _ _ _).scale _),
    Fraction.scale_val,Fraction.scale_val,Fraction.scale_val,limit_val] at m
  have delta := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (grid_mem hi.le).1 hl 2)
    (Nat.cast_nonneg (α:=ℝ) (sharedPair j).2)
  push_cast at m
  unfold commonTest
  linarith only [a,b,c,m,delta]

end BypassFinite.SharedGrid

