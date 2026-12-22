module
public import SPAnalysis.Fields
import all SPAnalysis.Fields
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
@[expose] public section


noncomputable section
open MeasureTheory Complex
open scoped BigOperators ComplexConjugate

namespace SurveyPropagation.Fourier

def node (n : ℕ) (t : ℝ) : ℂ := ⟨(n:ℝ)/2,t⟩
def density (n : ℕ) (t : ℝ) : ℝ := 2*‖Gamma (node n t)‖^2/(Real.pi*n.factorial)

theorem density_nonneg (n : ℕ) (t : ℝ) : 0 ≤ density n t := by unfold density; positivity

theorem density_step (n : ℕ) (t : ℝ) (hn : node n t ≠ 0) :
    density (n+2) t = density n t * (((n:ℝ)/2)^2+t^2)/((n+1:ℝ)*(n+2)) := by
  have hn' : node (n+2) t = node n t + 1 := by apply Complex.ext <;> simp [node]; ring
  have hsq : ‖node n t‖^2 = ((n:ℝ)/2)^2+t^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change (n:ℝ)/2*((n:ℝ)/2)+t*t=_
    ring
  unfold density
  rw [hn',Gamma_add_one _ hn, norm_mul,mul_pow,hsq,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have hn₁ : (n:ℝ)+1 ≠ 0 := by positivity
  have hn₂ : (n:ℝ)+1+1 ≠ 0 := by positivity
  have hn₃ : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hn₁,hn₂,hn₃]
  ring

theorem beta_density (m : ℕ) (t : ℝ) :
    (density (m+1) t : ℂ) = 2*betaIntegral (node (m+1) t) (conj (node (m+1) t)) /
      ((Real.pi:ℂ)*(m+1)) := by
  let s := node (m+1) t
  have hs : 0 < s.re := by dsimp [s,node]; positivity
  have hconj : 0 < (conj s).re := by simpa using hs
  have hsum : s+conj s = (m:ℂ)+1 := by
    rw [Complex.add_conj]
    dsimp [s,node]
    push_cast
    ring
  change (density (m+1) t : ℂ) = 2*betaIntegral s (conj s)/_
  rw [betaIntegral_eq_Gamma_mul_div _ _ hs hconj, hsum, Gamma_nat_eq_factorial, Gamma_conj, mul_conj']
  unfold density
  rw [Nat.factorial_succ]
  push_cast
  dsimp [s]
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp]

theorem density_one (t : ℝ) : density 1 t = 2/Real.cosh (Real.pi*t) := by
  let s := node 1 t
  have hc : 1-s = conj s := by apply Complex.ext <;> norm_num [s,node]
  have hπ : (Real.pi:ℂ)*s = (Real.pi:ℂ)/2+((Real.pi*t:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [s,node,Complex.mul_re,Complex.mul_im]; ring
  have hh := Gamma_mul_Gamma_one_sub s
  rw [hc,Gamma_conj,mul_conj',hπ,Complex.sin_add_mul_I,Complex.sin_pi_div_two,
    Complex.cos_pi_div_two] at hh
  simp only [one_mul,zero_mul,add_zero, ← Complex.ofReal_cosh] at hh
  have hh' : ‖Gamma s‖^2 = Real.pi/Real.cosh (Real.pi*t) := by exact_mod_cast hh
  change 2*‖Gamma s‖^2/(Real.pi*↑(Nat.factorial 1))=_
  rw [hh']
  simp only [Nat.factorial_one,Nat.cast_one,mul_one]
  field_simp [Real.pi_ne_zero,(Real.cosh_pos _).ne']

theorem density_zero {t : ℝ} (ht : 0 < t) : density 0 t = 2/(t*Real.sinh (Real.pi*t)) := by
  let s := node 0 t
  have hs : conj s ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp [s,node] at h'
    exact ht.ne' h'
  have hc : 1-s = conj s+1 := by apply Complex.ext <;> simp [s,node]
  have hs' : conj s = -(t:ℂ)*I := by apply Complex.ext <;> simp [s,node]
  have hπ : (Real.pi:ℂ)*s = ((Real.pi*t:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [s,node,Complex.mul_re,Complex.mul_im]
  have hh := Gamma_mul_Gamma_one_sub s
  rw [hc,Gamma_add_one _ hs,Gamma_conj,hπ,Complex.sin_mul_I,← Complex.ofReal_sinh] at hh
  have hsn : 0 < Real.sinh (Real.pi*t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hb : ((Real.sinh (Real.pi*t):ℝ):ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hsn.ne') Complex.I_ne_zero
  have step := (eq_div_iff hb).mp hh
  rw [show Gamma s*(conj s*conj (Gamma s))=conj s*(Gamma s*conj (Gamma s)) by ring, mul_conj', hs'] at step
  have algebra (a b c : ℂ) : (-a*I*b)*(c*I) = a*b*c := by linear_combination -(a*b*c)*Complex.I_mul_I
  rw [algebra] at step
  have realStep : t*‖Gamma s‖^2*Real.sinh (Real.pi*t)=Real.pi := by exact_mod_cast step
  change 2*‖Gamma s‖^2/(Real.pi*↑(Nat.factorial 0))=_
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one]
  field_simp [Real.pi_ne_zero,ht.ne',hsn.ne']
  linarith only [realStep]

def coefficient (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | h+1 => ((h:ℂ)-z)*coefficient z h/((h:ℂ)+1)

theorem coefficient_step {n h : ℕ} {t : ℝ}
    (hb : ((n:ℝ)/2)^2 + t^2 ≤ 2*h*((n:ℝ)/2+1)+1) :
    ‖coefficient (node n t) (h+1)‖ ≤ ‖coefficient (node n t) h‖ := by
  have hsq : ‖(h:ℂ)-node n t‖^2 = ((h:ℝ)-(n:ℝ)/2)^2+t^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [node]
    ring
  have hi : ‖(h:ℂ) - node n t‖ ≤ (h:ℝ)+1 := by nlinarith [norm_nonneg ((h:ℂ)-node n t), Nat.cast_nonneg (α := ℝ) h]
  have hd : ‖(h:ℂ)+1‖ = (h:ℝ)+1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [coefficient,norm_div,norm_mul,hd,div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hi (norm_nonneg (coefficient (node n t) h))

theorem coefficient_tail {n H h : ℕ} {t : ℝ} (hH : H ≤ h)
    (hb : ((n:ℝ)/2)^2+t^2 ≤ 2*H*((n:ℝ)/2+1)+1) :
    ‖coefficient (node n t) h‖ ≤ ‖coefficient (node n t) H‖ := by
  induction h, hH using Nat.le_induction with
  | base => exact le_rfl
  | succ h hh ih =>
    apply (coefficient_step _).trans ih
    exact hb.trans (by gcongr)

end SurveyPropagation.Fourier
