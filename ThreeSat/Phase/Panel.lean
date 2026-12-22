module
public import CertifiedDecision
public import ThreeSat.Phase.Power
import all ThreeSat.Phase.Power
public meta import ThreeSat.Phase.Power
@[expose] public section


/-! Interpretation of the table at every principal power, including
purely imaginary arguments. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Phase

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024


variable {p : Atom} {N : ℕ}

theorem factor (h : Site p) (j k N : ℕ) :
    probe (arg N j k) (point p) = (exp (log (point p)/2))^j *
      ((Complex.exp (rotation N p))^k).re := by
  have he : (↑(log (point p)):ℂ)*arg N j k =
      ↑((j:ℝ)*(log (point p)/2))+(k:ℂ)*rotation N p := by
    unfold rotation
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Complex.add_re,Complex.add_im,
      Complex.I_re,Complex.I_im,arg] <;> ring
  rw [probe,wave_exp (point_ok h).1,he,Complex.exp_add,← Complex.ofReal_exp,
    Real.exp_nat_mul,Complex.exp_nat_mul,Complex.re_ofReal_mul]

def Y (j : ℕ) (p : Atom) := takePower j (half p,p.2)
def Z (N k : ℕ) (p : Atom) := takePhase k (turn N p)

theorem term (h : Site p) (hn : 0 < N) (j k : ℕ) :
    Holds (Y j p * Z N k p) (p.2 * probe (arg N j k) (point p)) := by
  rw [factor h,mul_left_comm]
  rw [← mul_assoc]
  exact (((half_ok h).pow j).scale p.2).mul ((turn_ok h hn).pow k).1

def Sites (L : Panel) := ∀ p ∈ L, Site p

theorem atoms_ok : Sites (marks atoms) := by
  have he : (marks atoms).all (fun p => decide (0 < p.1 ∧ p.1 ≤ square)) = true := by record_decision
  simpa only [Sites,Site,List.all_eq_true,decide_eq_true_eq] using he

theorem eval_ok (hn : 0 < N) (j k : ℕ) {L : Panel} (hl : Sites L) {a : Box} {x : ℝ}
    (h : Holds a x) :
    Holds (blend (L.map (Y j)) (L.map (Z N k)) a)
      (x+Quadrature.eval Reference.square L (probe (arg N j k))) := by
  induction L generalizing a x with
  | nil => simpa [blend]
  | cons p L ih =>
    rw [List.map_cons,List.map_cons,blend,eval_cons,← add_assoc]
    exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (h.add (term (hl p (List.mem_cons_self ..)) hn j k))

theorem get {α : Type} [Inhabited α] (f : ℕ → α) {j n : ℕ} (hj : j < n) :
    lookup (arr n f) j = f j := by simp [lookup,arr,Array.getD,hj]

theorem panel_ok {μ : Measure Msg} (h : Realizes μ atoms)
    (hn : 0 < N) {J K j k : ℕ} (hj : j < J) (hk : k < K) :
    Holds (cell (panel N (marks atoms) J K) j k) (readout μ (arg N j k)) := by
  simp only [cell,panel,get _ hj,get _ hk,real,imag,List.map_map]
  have hw := (eval_ok hn j k atoms_ok Enclosure.zero).div Reference.scale_pos
  rw [zero_add] at hw
  rw [readout,h,act]
  simp only [one_mul]
  exact hw

end ThreeSat.Phase

