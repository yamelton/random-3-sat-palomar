module
public import ThreeSat.Radar.Beam
import all ThreeSat.Radar.Beam
@[expose] public section


/-! Rounding the moment coordinates once suffices for every row. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

variable {n : ℕ} {Y : Array Box} {p : Beam} {x : ℝ} {a : Bool} {L : Nodes}

theorem round {b : Box} (hb : Holds b x) (h : tight b = true) :
    |x*unit - center b| ≤ (2:ℝ) := by
  have he := floor_bounds (b.mid * unit) Enclosure.pos
  have hf : (b.err:ℝ)*unit ≤ D := by exact_mod_cast of_decide_eq_true h
  have hh := (mul_le_mul_of_nonneg_right hb unit_pos.le).trans hf
  rw [← abs_of_pos unit_pos,← abs_mul] at hh
  apply le_of_mul_le_mul_right _ dpos
  rw [← abs_of_pos dpos,← abs_mul,abs_of_pos dpos,abs_le,center]
  rw [Int.cast_mul] at he
  constructor <;> linarith only [he.1,he.2,(abs_le.mp hh).1,(abs_le.mp hh).2,dpos]

theorem term {y : ℝ} {b : Box} (h : Holds b y) (ht : tight b = true)
    (q : Big) (i : ℕ) :
    |part q i * y * D - (val q i:ℝ) * center b * 2^163| ≤
      |(val q i:ℝ)| * (2 * 2^163) := by
  rw [show part q i * y * D - (val q i:ℝ) * center b * 2^163 =
    (val q i:ℝ) * ((y*unit-center b)*2^163) by
      unfold part S unit D; push_cast; ring]
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^163)]
  gcongr; exact round h ht

theorem predict {g : ℕ → ℝ} {q : Big} (hp : (stats q n).1 ≤ 16*S)
    (hv : n = Y.size) (ht : Y.all tight = true)
    (h : ∀ i < n, Holds (get Y i) (g i)) :
    Holds (predictor (split n radix q) (vec n Y)) (∑ i ∈ range n, part q i * g i) := by
  have hb (i : ℕ) (hi : i ∈ range n) :
      |part q i * g i * D - (val q i:ℝ) * ↑(val (Y.map center) i) * 2^163| ≤
        |(val q i:ℝ)| * (2 * 2^163) := by
    have hu := mem_range.mp hi
    have hw : i < Y.size := hv ▸ hu
    have he : tight (get Y i) = true := by
      rw [Array.all_eq_true] at ht
      simpa [get,Array.getD,hw] using ht i hw
    rw [Linear.val,Linear.val,Packet.get_map hw _ default]
    exact term (h i hu) he q i
  simp only [Holds,vec,predictor,exactDot_eq,Int.cast_mul,Int.cast_sum,
    Int.cast_pow,Int.cast_ofNat,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [← sum_mul]
  have hw : ∑ i ∈ range n, |(val q i:ℝ)| ≤ 16 * (S:ℝ) := by
    rw [sum_stats] at hp; exact_mod_cast hp
  exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans (by norm_num [S])

theorem project_ok {Y : Box} (h : Holds Y (exp (-x))) (a : Bool) (L : Nodes)
    (i : ℕ) (hi : i < L.size) :
    Holds (get (project a L Y) i) (input a L i (1-exp (-x))*mode a x) := by
  dsimp only [get,project]
  rw [Packet.get_map hi _ default]
  have hw : Holds (if a then 1 else Y*Y) (mode a x) := by
    cases a
    · exact h.mul h
    · exact Enclosure.one
  exact ((scale_ok L i).mul (base_ok (Enclosure.one.sub h) a L i)).mul hw

theorem action {Y : Box} (h : Holds Y (exp (-x))) (hp : fits L.size p = true)
    (ht : (project a L Y).all tight = true) :
    let V := vec L.size (project a L Y)
    Has ⟨predictor (split L.size radix p.re) V,predictor (split L.size radix p.im) V⟩
      (model a L p (1-exp (-x))*mode a x) := by
  obtain ⟨_,_,_,hr,hi⟩ := fits_ok hp
  have hx : L.size = (project a L Y).size := by simp only [project,Array.size_map]
  have h₁ := predict hr hx ht (project_ok h a L)
  have h₂ := predict hi hx ht (project_ok h a L)
  simp only [model,Has,sum_mul,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    matrix,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,zero_add,mul_assoc]
  exact ⟨h₁,h₂⟩

end ThreeSat.Radar
