module
public import ThreeSat.Approximation.Pass
import all ThreeSat.Approximation.Pass
@[expose] public section


/-! At fixed depth the accumulated error converges to an integral
bounded by the continuous path estimate. Both sources of noise use
the same estimate. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation

open Path Transport
namespace Sequence
variable {T : Process} (A : Sequence T)


theorem waves {K : ℝ} (hk : ∀ (b : Bool) (k : ℕ),
    Integrable (paths T b k) (Path.independent T b) ∧
    (∫ s, paths T b k s ∂Path.independent T b) ≤ K*ratio T^k)
    (e : ℝ) (b : Bool) (l k : ℕ) {D : ℕ → Test} {d : Test} {B : ℝ} (hd : Vary D d B)
    (hz : Diagonal d) (hl : ∀ s, d s ≤ 4 * paths T b k s) :
    ∃ x : ℝ, Tendsto (fun n => (A.S n).wave e b l (D n)) atTop (𝓝 x) ∧
      x ≤ 4*(K*ratio T^(l+k)) := by
  induction l generalizing b D d B k with
  | zero =>
    rw [zero_add]
    haveI : IsProbabilityMeasure (Path.independent T b) := by unfold Path.independent; infer_instance
    have he := ((A.input b).prod (A.input b)).vary hd
    refine ⟨_,he,?_⟩
    exact ((Mean.of_int hd.int).mono ((Mean.of_int (hk b k).1).scale 4) hl).trans
      (mul_le_mul_of_nonneg_left (hk b k).2 (by norm_num))
  | succ l ih =>
    obtain ⟨B',hb⟩ := A.change hd b
    obtain ⟨x,hx,hu⟩ := ih (!b) (k+1) hb (diag _ hz) (dominated hd b k hl)
    rw [show l+1+k = l+(k+1) by omega]
    refine ⟨x,?_,hu⟩
    have hh := ((A.error hd b hz).scale e).add hx
    rw [zero_add] at hh
    exact hh

theorem prepared (hr : 63/10 ≤ (T.rate:ℝ)) :
    Prepared A.S (width T/3) (Degree.envelope (width T)) (ratio T) := by
  refine ⟨⟨ratio_pos T,ratio_lt T⟩,A.bound,A.canon,(Degree.density A.pos).comp A.large,
    (Degree.free A.pos).comp A.large,A.drift,?_⟩
  obtain ⟨K,hk,hu⟩ := decay T hr
  have hh (b : Bool) (k : ℕ) :=
    And.intro (hu b k _ (independent_ok T b)).1 (hu b k _ (independent_ok T b)).2.2
  refine ⟨4*K+1,by positivity,fun d b => ?_⟩
  have hc : 4*(K*ratio T^(d+0)) < (4*K+1)*ratio T^d := by
    rw [add_mul,one_mul,mul_assoc]
    exact lt_add_of_pos_right _ (pow_pos (ratio_pos T) _)
  have he : paths T b 0 = distance := by cases b <;> rfl
  obtain ⟨_,h₁,u₁⟩ := A.waves hh 1 b d 0 diff_varies diff_diagonal (by rw [he]; exact diff_le_dist)
  obtain ⟨_,h₂,u₂⟩ := A.waves hh 0 b d 0 clip_varies clip_diagonal (by rw [he]; exact clip_le_dist)
  exact (h₁.eventually_le_const (u₁.trans_lt hc)).and (h₂.eventually_le_const (u₂.trans_lt hc))

end Sequence
end ThreeSat.Approximation
