module
public import ThreeSat.Encode.Format
import all ThreeSat.Encode.Format
public import ThreeSat.Encode.Factorial
import all ThreeSat.Encode.Factorial
@[expose] public section


/-! Limit of the cost of representing fixed counts and labelled sockets. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {α ι : Type} [Fintype ι] {l : Filter α} {N : α → ℝ}
    {s : α → ι → ℕ} {S : ι → ℝ}

def massH (S : ι → ℝ) := stir (∑ i, S i) - ∑ i, stir (S i)

theorem massH_eq (S : ι → ℝ) :
    massH S = (∑ i, S i) * log (∑ i, S i) - ∑ i, S i * log (S i) := by
  simp only [massH,stir,sum_sub_distrib]; ring

theorem sum_scale (hs : Scaled l N s S) :
    Tendsto (fun z => ((∑ i, s z i:ℕ):ℝ) / N z) l (𝓝 (∑ i, S i)) := by
  simpa only [Nat.cast_sum,sum_div] using tendsto_finset_sum univ (fun i _ => hs i)

theorem dot_scale (hs : Scaled l N s S) (f : ι → ℝ) :
    Tendsto (fun z => (∑ i, (s z i:ℝ) * f i) / N z) l (𝓝 (∑ i, S i * f i)) := by
  simpa only [sum_div,div_mul_eq_mul_div] using
    tendsto_finset_sum univ (fun i _ => (hs i).mul_const (f i))

theorem dot_nat (hs : Scaled l N s S) (f : ι → ℕ) :
    Tendsto (fun z => ((∑ i, s z i * f i:ℕ):ℝ) / N z) l (𝓝 (∑ i, S i * f i)) := by
  simpa only [Nat.cast_sum,Nat.cast_mul] using dot_scale hs (fun i => (f i:ℝ))

theorem fact_scale (hs : Scaled l N s S) (hN : Tendsto N l atTop) (hp : ∀ i, 0 < S i) :
    Tendsto (fun z => (log (fact (s z)) - (∑ i, s z i:ℕ) * log (N z)) / N z) l
      (𝓝 (∑ i, stir (S i))) := by
  refine (tendsto_finset_sum univ (fun i _ => fac_limit hN (hp i) (hs i))).congr ?_
  intro z
  simp only [centered,← sum_div,sum_sub_distrib,← sum_mul,fact,Nat.cast_prod,Nat.cast_sum]
  rw [log_prod _ _ (by intro i _; exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]

theorem allocation_limit [Nonempty ι] (hs : Scaled l N s S) (hN : Tendsto N l atTop)
    (hp : ∀ i, 0 < S i) :
    Tendsto (fun z => Format.allocated (s z) / N z) l (𝓝 (massH S)) := by
  have hh := fac_limit hN (sum_pos (fun i _ => hp i) univ_nonempty) (sum_scale hs)
  refine (hh.sub (fact_scale hs hN hp)).congr ?_
  intro z
  rw [← sub_div,centered,sub_sub_sub_cancel_right]
  rfl

theorem edge_limit {u : α → ℕ} {a : ℝ} (ha : 0 < a)
    (hu : Tendsto (fun z => (u z:ℝ) / N z) l (𝓝 a))
    (hs : Scaled l N s S) (hN : Tendsto N l atTop) (hp : ∀ i, 0 < S i) :
    Tendsto (fun z => (((∑ i, s z i:ℕ):ℝ) * log (u z * 2:ℝ) - log (fact (s z))) / N z) l
      (𝓝 ((∑ i, S i) * log (a * 2) - ∑ i, stir (S i))) := by
  have he := (sum_scale hs).mul ((hu.mul_const 2).log (by positivity))
  refine (he.sub (fact_scale hs hN hp)).congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    (int_top hN ha hu).eventually (eventually_gt_atTop 0)] with z hz hz'
  rw [div_mul_eq_mul_div _ _ (2:ℝ),log_div (by positivity) hz.ne']
  ring

end ThreeSat.Encode

