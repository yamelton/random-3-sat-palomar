module
public import ThreeSat.Approximation.Functions
import all ThreeSat.Approximation.Functions
@[expose] public section


/-! Continuity of each half step of the reverse path. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation

open Path Transport
namespace Sequence
variable {T : Process} (A : Sequence T)


variable {D : ℕ → Test} {d : Test} {B : ℝ} (hd : Vary D d B)
include hd

theorem error (b : Bool) (hz : Diagonal d) :
    Vanishes (fun n => (A.S n).extra b (D n)) := by
  have hh := (A.outputLaw b).vary (((A.closed b).vary hd).comp
    (continuous_id.prodMk continuous_id))
  simp only [id_eq,hz _,integral_zero] at hh
  exact hh

theorem columns :
    Vary (fun n => (A.S n).push false (D n)) (Path.clause T d) (2*B) := by
  have he := ((hd.comp slot_cont).integrate (A.input true)).scale
    (tendsto_const_nhds (x := (2:ℝ))) (C := 2) (fun n => by norm_num)
  have heq : (fun n => (A.S n).push false (D n)) =
      (fun n s => 2 * ((A.S n).pool true).E (fun v => D n (slot v s))) :=
    funext fun n => funext (column_push _ _)
  rw [heq]
  exact he

theorem sites :
    Vary (fun n => (A.S n).push true (D n)) (Path.site T d) (7*(B+B)) := by
  have hh := (A.closed true).vary hd
  have he := ((hh.comp raise_cont).add (hh.comp lower_cont)).integrate A.fieldLaw
  have hb (n : ℕ) : |slope (width T) (A.m n)/2| ≤ 7 := by
    rw [abs_of_pos (half_pos (slope_pos A.pos _))]
    exact (div_le_div_of_nonneg_right (slope_le A.pos _) (by norm_num)).trans
      ((half T).trans_le T.upper)
  have heq : (fun n => (A.S n).push true (D n)) =
      (fun n s => slope (width T) (A.m n)/2 *
        (markedLaw A.pos (A.m n) ((A.S n).pool false)).E
        (both (Scheme.duplicate ((A.S n).L.kernel true) (D n)) s)) :=
    funext fun n => funext (site_push A.pos (A.m n) (A.S n) rfl _)
  rw [heq]
  exact he.scale A.scaleLimit hb

def pass (T : Process) (b : Bool) (d : Test) := if b then Path.site T d else Path.clause T d

theorem change (b : Bool) :
    ∃ B' : ℝ, Vary (fun n => (A.S n).push b (D n)) (pass T b d) B' := by
  cases b
  · exact ⟨_,A.columns hd⟩
  · exact ⟨_,A.sites hd⟩

omit hd in
theorem diag (b : Bool) (hz : Diagonal d) : Diagonal (pass T b d) := by
  intro x
  cases b
  · simp [pass,Path.clause,slot,hz _]
  · simp [pass,Path.site,both,Path.raise,Path.lower,hz _]

theorem dominated (b : Bool) (k : ℕ) (hl : ∀ s, d s ≤ 4*paths T b k s) :
    ∀ s, pass T b d s ≤ 4*paths T (!b) (k+1) s := by
  obtain ⟨c,hc⟩ := paths_growth T b k
  intro s
  cases b
  · change 2*(∫ v, d (slot v s) ∂T.data.ν) ≤ 4*(2*(∫ v, paths T false k (slot v s) ∂T.data.ν))
    have hi := (hd.comp (show Continuous (fun v => slot v s) by unfold slot; fun_prop)).int
      (μ := T.data.ν)
    have hu := (Mean.of_int hi).mono ((Mean.of_int (clause_int T hc s).1).scale 4)
      (fun _ => hl _)
    linarith only [hu]
  · change (T.rate:ℝ)*(∫ p, both d s p ∂T.data.law) ≤
      4*((T.rate:ℝ)*(∫ p, both (paths T true k) s p ∂T.data.law))
    have hi := (((hd.comp raise_cont).add (hd.comp lower_cont)).comp
      (show Continuous (fun p : Stability.Pair => (p,s)) by fun_prop)).int (μ := T.data.law)
    have hu := (Mean.of_int hi).mono ((Mean.of_int (site_int T hc s).1).scale 4)
      (fun p => by simp only [both,mul_add]; exact add_le_add (hl _) (hl _))
    exact (mul_le_mul_of_nonneg_left hu T.rate.2).trans_eq (mul_left_comm _ 4 _)

end Sequence
end ThreeSat.Approximation
