module
public import SatCalc.Field
import all SatCalc.Field
public import ThreeSat.Quadrature.Dyadic
import all ThreeSat.Quadrature.Dyadic
@[expose] public section


/-! Finite signed measures on a grid. This module is also the integer
linear algebra used by the compound Poisson certificate. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Propagation

open ThreeSat.Tree ThreeSat.Quadrature


theorem magnitude_eq (x : ℤ) : magnitude x = |x| := by
  rw [magnitude,abs_eq_max_neg]

theorem read_build (n : ℕ) (f : ℕ → ℤ) {i : ℕ} (hi : i < n) :
    read (build n f) i = f i := by
  simp [read,build,hi]

theorem total_eq (n : ℕ) (f : ℕ → ℤ) : total n f = ∑ i ∈ range n, f i := by
  have he (k : ℕ) (x : ℤ) : collect f k x = x + ∑ i ∈ range k, f i := by
    induction k generalizing x with
    | zero => simp [collect]
    | succ k ih => rw [collect,ih,sum_range_succ]; ring
  simp [total,he]

theorem sum_list {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset f List.nodup_range,List.toFinset_range]

namespace Grid
variable (G : Grid)

def rule (v : Vec) : Rule := (List.range G.size).map fun i => (G.site i,read v i)
noncomputable def x (i : ℕ) := (G.site i:ℝ)/G.den
noncomputable def dot (v : Vec) (f : ℝ → ℝ) :=
  ∑ i ∈ range G.size, (read v i:ℝ)*f (G.x i)

def Good : Prop := 0 < G.den ∧ 0 < G.size ∧ G.site 0 = G.den ∧
  ∀ i < G.size, G.x i ∈ Ioc (0:ℝ) 1

theorem rule_dot (v : Vec) (f : ℝ → ℝ) : eval G.den (G.rule v) f = G.dot v f := by
  simp only [eval,rule,List.map_map,Function.comp_def,sum_list]; rfl

theorem dot_add (v w : Vec) (f : ℝ → ℝ) : G.dot (G.add v w) f = G.dot v f+G.dot w f := by
  unfold dot
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [add,read_build _ _ (mem_range.mp hi),Int.cast_add,add_mul]

theorem dot_one (v : Vec) :
    G.dot v (fun _ => 1) = mass (G.rule v) := by
  simp [dot,mass,rule,Function.comp_def,sum_list]

theorem dot_zero (f : ℝ → ℝ) : G.dot #[] f = 0 := by simp [dot,read]

theorem dot_start (hg : G.Good) (a : ℤ) (f : ℝ → ℝ) :
    G.dot #[a] f = (a:ℝ)*f 1 := by
  have he : G.x 0 = 1 := by rw [x,hg.2.2.1,div_self (by exact_mod_cast hg.1.ne')]
  rw [dot,sum_eq_single_of_mem 0 (mem_range.mpr hg.2.1)]
  · simp [read,he]
  intro i _ h
  have hh : ¬ i < (#[a] : Vec).size := by simp; omega
  simp [read,Array.getElem?_eq_none (le_of_not_gt hh)]

theorem dot_le (hg : G.Good) (v : Vec) {M : ℝ} {f : ℝ → ℝ} (hf : Test f M) :
    |G.dot v f| ≤ (variation (G.rule v):ℝ)*M := by
  rw [← rule_dot]
  apply eval_le
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact hf.bound (Ioc_subset_Icc_self (hg.2.2.2 i (List.mem_range.mp hi)))

end Grid

end ThreeSat.Propagation
