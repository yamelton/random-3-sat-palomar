module
public import BypassFinite.Data
import all BypassFinite.Data
@[expose] public section


/-! Clear denominators in the two scalar witness inequalities.
The integer for qzero has scale 3·32000·10^18. The two price
comparisons use scale 3·32000·10^36. -/

open Finset ThreeSat ThreeSat.Stability
noncomputable section
namespace BypassFinite
namespace Pay

set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def qp (h r : ℕ) := (8*32000+12*h)*r*10^9
def qm (h r : ℕ) := 12*h*10^18 + 3*(32000+h)*r^2
def qn (h r : ℕ) := qp h r - qm h r

def cert (h r c T U : ℕ) :=
  let v := qn h r
  let a := 3*32000*10^24*c
  Nat.ble r (10^9) && Nat.ble (qm h r) (qp h r) &&
  Nat.ble (6*(32000+h)*r*10^9) (v+(32000+9*h)*10^18) &&
  Nat.ble (r^2*v) a &&
  Nat.ble ((r^2*v+12*h*r*10^27)*U + T*(3*32000*10^36))
    ((a + 6*(32000+h)*r^2*10^18)*U)

def level (h : ℕ) : ℝ := 1 + h/32000
def coord (r : ℕ) : ℝ := r/10^9
def fee (c : ℕ) : ℝ := c/10^12

theorem qn_cast {h r : ℕ} (hm : qm h r ≤ qp h r) :
    (qn h r : ℝ) = 3*32000*10^18 * qzero (level h) (coord r) := by
  rw [qn,Nat.cast_sub hm,qp,qm]
  push_cast
  unfold level coord qzero
  ring

theorem lift_le {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h

theorem cert_ok {h r c T U : ℕ} (hu : 0 < U) (hc : cert h r c T U = true) :
    Witness (level h) ((T:ℝ)/U) (fee c) (coord r) := by
  simp only [cert,Bool.and_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨hr,hm⟩,hp⟩,hx⟩,hy⟩ := hc
  have he := qn_cast hm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold coord
    positivity
  · unfold coord
    have h₁ := lift_le hr
    push_cast at h₁
    linarith only [h₁]
  · have hh : 0 ≤ (qn h r : ℝ) := by positivity
    linarith only [he,hh]
  · have ht := lift_le hp
    push_cast at ht
    rw [he] at ht
    unfold level coord at *
    linarith only [ht]
  · have ht := lift_le hx
    push_cast at ht
    rw [he] at ht
    unfold coord fee at *
    linarith only [ht]
  · have ht := lift_le hy
    push_cast at ht
    rw [he] at ht
    have hh : 0 < (U:ℝ) := by exact_mod_cast hu
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hh]
    unfold coord level kappa fee at *
    linarith only [ht]

#print axioms cert_ok
end Pay
end BypassFinite
