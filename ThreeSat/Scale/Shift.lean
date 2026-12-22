module
public import ThreeSat.Scale.Balance
import all ThreeSat.Scale.Balance
@[expose] public section


/-! A uniform shift estimate from the exact integration by parts identity. -/
open Finset ThreeSat.Discrete Real
open ThreeSat.Matching (unitCount)
open scoped Classical
noncomputable section

namespace ThreeSat.Scale
variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {N : ℕ}

theorem shift_identity (hv : valid v) (N : ℕ) (i : ι) (h : Vec ι → ℝ) :
    N*v i*(1-v i) * ((profile N v).E h - (profile N v).E (h ∘ dec i)) =
    (profile N v).E (fun x =>
      fluct N v i x * (v i*h x + (1-v i)*h (dec i x))) := by
  let P := profile N v
  have H := balance hv N i h
  change _ = (1-v i) * P.E (part i h) at H
  have he (x : Vec ι) :
      fluct N v i x * (v i*h x + (1-v i)*h (dec i x)) =
      fluct N v i x * h x - (1-v i) * part i h x +
      (N*v i*(1-v i)) * (h x - (h ∘ dec i) x) := by
    simp only [fluct,part,Δ,Function.comp_apply]
    ring
  simp_rw [he]
  rw [Law.E_add,Law.E_sub,Law.E_scale,Law.E_scale,Law.E_sub,H]
  simp [P]

theorem single_shift (hv : valid v) (N : ℕ) (i : ι) :
    N*v i*(1-v i) * (profile N v).tv ((profile N v).map (dec i)) ≤ √N := by
  let P := profile N v
  let h := P.chooseTest (P.map (dec i))
  have hr (x : Vec ι) : h x ∈ Set.Icc (0:ℝ) 1 := P.test_range _ _
  change N*v i*(1-v i) * (P.E h - P.E (h ∘ dec i)) ≤ _
  rw [shift_identity hv]
  refine le_trans ((profile N v).E_mono ?_) (deviation hv N i)
  intro x
  have he : v i*h x + (1-v i)*h (dec i x) ∈ Set.Icc (0:ℝ) 1 := by
    have hp := sub_nonneg.mpr (hv i).2
    exact ⟨add_nonneg (mul_nonneg (hv i).1 (hr x).1) (mul_nonneg hp (hr _).1),
      (add_le_add (mul_le_of_le_one_right (hv i).1 (hr x).2)
        (mul_le_of_le_one_right hp (hr _).2)).trans_eq (by ring)⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) he.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) he.2)

def move (d : Vec ι) (x : Vec ι) := x - d
def length (d : Vec ι) := ∑ i, d i

theorem length_inc (i : ι) (d : Vec ι) : length (inc i d) = length d + 1 := by
  simp [length,inc,unitCount,sum_add_distrib]

theorem length_zero {d : Vec ι} : length d = 0 ↔ d = 0 := by
  simp [length,funext_iff]

theorem split_step {d : Vec ι} (h : length d ≠ 0) : ∃ i d', d = inc i d' := by
  have hn := mt length_zero.mpr h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine ⟨i,dec i d,?_⟩
  ext j
  by_cases he : i = j
  · subst j
    rw [inc_self,dec_self]
    exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)).symm
  · rw [inc_diff he,dec_diff he]

omit [Fintype ι] in
theorem move_inc (i : ι) (d : Vec ι) : move (inc i d) = dec i ∘ move d := by
  ext
  simp [move,inc,dec,Nat.sub_sub]

theorem multi_shift (P : Law (Vec ι)) {r : ℝ} (h : ∀ i, P.tv (P.map (dec i)) ≤ r)
    (d : Vec ι) : P.tv (P.map (move d)) ≤ length d * r := by
  refine @WellFounded.induction (Vec ι) (fun d e => length d < length e)
    (measure length).wf (fun d => P.tv (P.map (move d)) ≤ length d * r) d ?_
  intro d ih
  ·
    by_cases hz : length d = 0
    · rw [hz,length_zero.mp hz]
      simp [show move (0 : Vec ι) = id by ext; simp [move]]
    obtain ⟨i,d',rfl⟩ := split_step hz
    have hd := ih d' (show length d' < length (inc i d') by rw [length_inc]; omega)
    rw [move_inc,← Law.map_map,length_inc,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (P.tv_triangle (P.map (dec i)) _).trans (add_le_add (h i)
      (((P.tv_map (P.map (move d')) (dec i))).trans hd))

theorem profile_shift (hv : valid v) (N : ℕ) {b : ℝ} (hb : 0 < b)
    (h : ∀ i, b ≤ N*v i*(1-v i)) (d : Vec ι) :
    (profile N v).tv ((profile N v).map (move d)) ≤ length d * (√N/b) := by
  apply multi_shift
  intro i
  rw [le_div_iff₀ hb,mul_comm]
  exact (mul_le_mul_of_nonneg_right (h i) (Law.tv_range _ _).1).trans (single_shift hv N i)

end ThreeSat.Scale
