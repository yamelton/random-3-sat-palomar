module
public import ThreeSat.Radar.Beam
import all ThreeSat.Radar.Beam
@[expose] public section


/-! The complex exponential is evaluated as a product of an amplitude
and an integer power of a common phase. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open Complex (I)
def rotor (x : ℝ) : ℂ := ((-x/28:ℝ):ℂ)*I

variable {x : ℝ} {a : Bool} {Y : Box} {n : ℕ} {p : Beam}

theorem amplitude (hx : Holds Y x) (hb : |x| ≤ 60) (a : Bool) (hp : fits n p = true) :
    Holds (get (expo a Y) p.key.1) (exp (power a p * (-x/2))) := by
  have he := hx.neg.div (d:=2) (by decide)
  rw [Int.cast_ofNat] at he
  rw [expo,arr_lookup _ (Nat.lt_succ_of_le (fits_ok hp).1),Real.exp_nat_mul]
  exact (he.exp (by rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)).pow _

theorem rotor_ok (hx : Holds Y x) (hb : |x| ≤ 60) :
    Has (CBox.evalExp ⟨0,(-Y).div 28⟩) (Complex.exp (rotor x)) := by
  have hh := hx.neg.div (d:=28) (by decide)
  rw [Int.cast_ofNat] at hh
  have he : Has ⟨0,(-Y).div 28⟩ (rotor x) := by
    simp only [Has,rotor,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_one,add_zero,sub_zero]
    exact ⟨Enclosure.zero,hh⟩
  refine he.exp ?_
  rw [rotor,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_neg,abs_of_pos (by norm_num : (0:ℝ)<28)]
  linarith only [hb]

theorem oscillation (hx : Holds Y x) (hb : |x| ≤ 60) {k : ℤ} (hk : |1+2*k| ≤ 364) :
    Has (adjust (phase Y) k) (Complex.exp ((1+2*(k:ℂ))*rotor x)) := by
  let j := (1+2*k).natAbs/2
  have ha : j < 183 := by rw [abs_le] at hk; unfold j; omega
  have he : 2*j+1 = (1+2*k).natAbs := by unfold j; omega
  have hh := (rotor_ok hx hb).pow (2*j+1)
  rw [← Complex.exp_nat_mul] at hh
  rw [he] at hh
  rw [adjust,phase,arr_lookup _ ha]
  rw [he]
  split
  next h =>
    rw [show (1+2*(k:ℂ)) = ((1+2*k).natAbs:ℂ) by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (by omega)]; push_cast; rfl]
    exact hh
  next h =>
    let z := Complex.exp (((1+2*k).natAbs:ℂ)*rotor x)
    have hw : Complex.exp ((1+2*(k:ℂ))*rotor x) = conj z := by
      unfold z rotor
      rw [← Complex.exp_conj,map_mul,map_natCast,map_mul,Complex.conj_I,Complex.conj_ofReal,
        ← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos (by omega)]
      push_cast; congr 1; ring
    rw [hw]
    exact ⟨hh.1,hh.2.neg⟩

theorem response_eq (a : Bool) (p : Beam) (x : ℝ) :
    response a p x = (exp (power a p * (-x/2)):ℂ) *
      Complex.exp ((1+2*(p.key.2:ℂ))*rotor x) - ((if a then exp (-x) else (0:ℝ)):ℂ) := by
  rw [response,Complex.ofReal_exp (power a p * (-x/2)),← Complex.exp_add,Complex.ofReal_zero]
  congr 2
  apply Complex.ext <;> simp [rotor,exponent,Complex.mul_re,Complex.mul_im] <;> ring

def bias (a : Bool) (u : Box) : Box := if a then u else 0

theorem target_ok (hx : Holds Y x) (hb : |x| ≤ 60) (a : Bool) (hp : fits n p = true) :
    Has (target (expo a Y) (phase Y) (bias a (-Y).evalExp) p)
      ((eta p:ℂ)*response a p x) := by
  have hr := amplitude hx hb a hp
  have hi := oscillation hx hb (fits_ok hp).2.1
  have ht : Holds (bias a (-Y).evalExp) (if a then exp (-x) else 0) := by
    cases a
    · exact Enclosure.zero
    · exact hx.neg.exp (by rw [abs_neg]; linarith)
  have hw : 0 < W := by norm_num [W]
  rw [response_eq]
  simp only [Has,target,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  simp only [apply_ite Complex.re,apply_ite Complex.im,Complex.ofReal_re,Complex.ofReal_im,ite_self,sub_zero]
  unfold eta
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (p.wt:ℝ),mul_comm (p.wt:ℝ)]
  exact ⟨(((hr.mul hi.1).sub ht).scale p.wt).div hw,
    ((hr.mul hi.2).scale p.wt).div hw⟩

end ThreeSat.Radar
