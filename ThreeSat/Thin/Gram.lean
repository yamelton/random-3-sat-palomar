module
public import ThreeSat.Thin.Cone
import all ThreeSat.Thin.Cone
@[expose] public section


/-! No spectral theorem is needed. A vector improving the quadratic
form would yield iterates with unbounded norm, contradicting the common
generating function majorant. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree
variable {L : ℕ} {u v : Vec} {P : Process}

def dot (L : ℕ) (u v : Vec) := ∑ l ∈ range L, u l * v l
def energy (P : Process) (L : ℕ) (u : Vec) :=
  ∑ j ∈ range L, moment P.data.ν (j+1) * adj P L u j ^ 2
def delta (P : Process) (L : ℕ) (u : Vec) :=
  dot L u (gram P L u) - size L u ^ 2

theorem dot_self (L : ℕ) (u : Vec) : dot L u u = size L u ^ 2 := by
  rw [size_sq]; simp only [dot,sq]

theorem dot_swap (L : ℕ) (u v : Vec) : dot L u v = dot L v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_adj (P : Process) (L : ℕ) (u v : Vec) :
    dot L u (action P L v) = dot L (adj P L u) v := by
  simp only [dot,action,adj,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem gram_bilinear (P : Process) (L : ℕ) (u v : Vec) :
    dot L u (gram P L v) =
      factor * ∑ j ∈ range L, moment P.data.ν (j+1) * adj P L u j * adj P L v j := by
  rw [gram,dot_adj,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold rev back; ring

theorem gram_energy (P : Process) (L : ℕ) (u : Vec) :
    dot L u (gram P L u) = factor * energy P L u := by
  rw [gram_bilinear,energy]
  simp only [sq,mul_assoc]

theorem dot_lower (L : ℕ) (u v : Vec) :
    2 * dot L u v ≤ size L u ^ 2 + size L v ^ 2 := by
  rw [dot,size_sq,size_sq,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (u i-v i)]

theorem gram_lower (P : Process) (L : ℕ) (u v : Vec) :
    2 * dot L u (gram P L v) ≤ dot L u (gram P L u) + dot L v (gram P L v) := by
  rw [gram_bilinear,gram_bilinear,gram_bilinear,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ factor_pos.le
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith only [mul_nonneg (moment_nonneg P.data.ν (j+1))
    (sq_nonneg (adj P L u j-adj P L v j))]

theorem increase (P : Process) (L : ℕ) (u : Vec) :
    size L u ^ 2 + 2 * delta P L u ≤ size L (gram P L u) ^ 2 ∧
    delta P L u ≤ delta P L (gram P L u) := by
  have he := gram_lower P L (gram P L u) u
  rw [dot_self] at he
  unfold delta
  constructor <;> linarith only [he,dot_lower L u (gram P L u)]

theorem iterate (P : Process) [P.data.Bounds] (hu : ∀ i < L, 0 ≤ u i) (n : ℕ) :
    ∃ v : Vec, (∀ i < L, 0 ≤ v i) ∧
      cone L (rev P L v) (∑ i ∈ range L, rev P L u i) ∧
      delta P L u ≤ delta P L v ∧
      size L u ^ 2 + 2*(n:ℝ)*delta P L u ≤ size L v ^ 2 := by
  induction n with
  | zero =>
    exact ⟨u,hu,cone_mass (fun _ _ => rev_nn hu _),le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,hh,hd,hs⟩ := ih
    obtain ⟨ha,hb⟩ := increase P L v
    exact ⟨gram P L v,fun _ _ => gram_nn hv _,cone_step P (fun _ _ => rev_nn hv _)
      (sum_nonneg fun _ _ => rev_nn hu _) hh,hd.trans hb,by push_cast; linarith only [hd,hs,ha]⟩

theorem contract (P : Process) [P.data.Bounds] (hu : ∀ i < L, 0 ≤ u i) :
    β * energy P L u ≤ q * size L u ^ 2 := by
  suffices hh : delta P L u ≤ 0 by
    rw [delta,gram_energy,factor,sub_nonpos,div_mul_eq_mul_div,div_le_iff₀ q_pos,
      mul_comm _ q] at hh
    exact hh
  by_contra! h
  let M := ∑ i ∈ range L, rev P L u i
  obtain ⟨n,hn⟩ := exists_nat_gt ((M*g 1)^2 / (2*delta P L u))
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨v,hv,hh,hd,hs⟩ := iterate P hu n
  have hb : size L (gram P L v)^2 ≤ (M*g 1)^2 :=
    action_bound P (fun _ _ => rev_nn hv _) hh
  linarith only [hn,hs,hb,hd,h,(increase P L v).1,sq_nonneg (size L u)]

end ThreeSat.Thin
