module
public import ThreeSat.Radar.Matrix
import all ThreeSat.Radar.Matrix
public import ThreeSat.Radar.Target
import all ThreeSat.Radar.Target
@[expose] public section


/-! Euclidean residual for an entire set of frequencies. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

variable {n : ℕ} {Y : Box} {p : Beam} {x : ℝ} {a : Bool} {L : Nodes} {A : Chart}

theorem size_sq {z : ℝ} (h : Holds Y z) : z^2 * (D:ℝ)^2 ≤ (Y.size:ℝ)^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h.bound _

theorem charge_ok {V : Split n} {U : Split n × Split n} {z : ℂ} {B : CBox}
    (h : Has (CBox.mk (predictor U.1 V) (predictor U.2 V)-B) z) :
    ‖z‖^2 * (D:ℝ)^2 ≤ charge V U B := by
  rw [Complex.sq_norm,Complex.normSq_apply,← sq,← sq,add_mul,charge,Int.cast_add,Int.cast_pow,
    Int.cast_pow]
  exact add_le_add (size_sq h.1) (size_sq h.2)

def mass (a : Bool) (x : Box) (p : Beam) :=
  target (expo a x) (phase x) (bias a (-x).evalExp) p

theorem close_row (hx : Holds Y x) (hb : |x| ≤ 60)
    (hr : ready L.size A = true) (ht : (project a L (-Y).evalExp).all tight = true)
    (i : ℕ) (hi : i < A.size) :
    ‖diff a L (beam A i) x‖^2 * (D:ℝ)^2 ≤
      charge (vec L.size (project a L (-Y).evalExp)) (get (prepare L.size A) i) (mass a Y (beam A i)) := by
  have hp := fit hr hi
  have hh := action (hx.neg.exp (by rw [abs_neg]; linarith)) hp ht
  dsimp only [get,prepare]
  rw [Packet.get_map hi _ default]
  exact charge_ok (hh.sub (target_ok hx hb a hp))

def goal (a : Bool) := (cutoff a:ℝ)/10^11

theorem attempt_ok (hx : Holds Y x) (hb : |x| ≤ 60)
    (hr : ready L.size A = true) (ht : attempt a L A (prepare L.size A) Y = true) :
    ∑ i ∈ range A.size, ‖diff a L (beam A i) x‖^2 ≤ goal a ^ 2 := by
  simp only [attempt,bill,Bool.and_eq_true,decide_eq_true_eq] at ht
  let f (i : ℕ) := charge (vec L.size (project a L (-Y).evalExp))
    (get (prepare L.size A) i) (mass a Y (beam A i))
  have hs : total A.size f * 10^22 ≤ (D * cutoff a)^2 := of_decide_eq_true ht.2
  have he : (total A.size f:ℝ) * 10^22 ≤ ((D:ℝ) * (cutoff a:ℝ))^2 := by exact_mod_cast hs
  have hi : ∑ i ∈ range A.size, ‖diff a L (beam A i) x‖^2 * (D:ℝ)^2 ≤ (total A.size f:ℝ) := by
    rw [total_eq,Int.cast_sum]
    exact sum_le_sum fun i him => close_row (a:=a) hx hb hr ht.1 _ (mem_range.mp him)
  rw [← sum_mul] at hi
  apply le_of_mul_le_mul_right _ (pow_pos dpos 2)
  apply hi.trans
  unfold goal; linarith only [he]

theorem samples (hr : ready L.size A = true) (ht : run a L A = true) :
    OnGrid (limit a) fun x => ∑ i ∈ range A.size, ‖diff a L (beam A i) x‖^2 ≤ goal a ^ 2 := by
  intro b k hk
  exact attempt_ok (offset_ok b k) (Packet.grid_bound hk) hr
    (allX_ok (a:=a) (f:=fun r j => attempt a L A (prepare L.size A) (offset r j)) ht b k hk)

end ThreeSat.Radar

