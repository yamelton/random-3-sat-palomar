module
public import ThreeSat.Reference.Jump
import all ThreeSat.Reference.Jump
public import ThreeSat.Propagation.Accuracy
import all ThreeSat.Propagation.Accuracy
@[expose] public section


/-! A dyadic transfer grid and the finite hypotheses for the
compound Poisson quadrature used at the centre of the interval. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


noncomputable def center : ℝ := 426678429402444381061 / 10^20
noncomputable def intensity : ℝ := 3 * center / 2

def grid (s : Vec) : Grid :=
  ⟨2052,fun i => read s (i%38)*2^(130-i/38),den⟩

def scheme (s : Vec) (R : Array Vec) : Scheme :=
  ⟨grid s,38,scale,6400176441036665715915,10^21,10^16,R⟩

def checkSites (s : Vec) :=
  decide ((grid s).site 0 = den) &&
    (List.range 2052).all fun i => decide (0 < (grid s).site i ∧ (grid s).site i ≤ den)

def checkBase (L : Atoms) (s : Vec) (R : Array Vec) :=
  (List.range 38).all fun i =>
    check den 66 64 (10^16) (raw L (read s i)) ((grid s).rule ((scheme s R).vec i))

theorem rate_eq (s : Vec) (R : Array Vec) : (scheme s R).plan.rate = intensity := by
  change (6400176441036665715915:ℤ)/(10^21:ℤ) = (intensity:ℝ)
  norm_num [intensity,center]

theorem intensity_range : intensity ∈ Icc (0:ℝ) 7 := by
  constructor <;> norm_num [intensity,center]

theorem sites {s : Vec} (ok : checkSites s) : (grid s).Good := by
  simp only [checkSites,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨den_pos,by change 0 < 2052; decide,ok.1,fun i hi => ?_⟩
  have ha := ok.2 i (List.mem_range.mpr hi)
  have hd : (0:ℝ) < den := by exact_mod_cast den_pos
  exact ⟨div_pos (by exact_mod_cast ha.1) hd,(div_le_one hd).mpr (by exact_mod_cast ha.2)⟩

theorem node {s : Vec} {i : ℕ} (hi : i < 38) :
    (grid s).x i = (read s i:ℝ)/2^24 := by
  simp only [Grid.x,grid,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,Nat.sub_zero]
  norm_num [den]
  ring

theorem models {L : Atoms} {s : Vec} {R : Array Vec} (ha : checkMarks L)
    (hs : checkSites s) (ht : (scheme s R).translates) (hb : checkBase L s R) :
    (scheme s R).plan.Models (act L) := by
  refine Scheme.models (sites hs) ht (show 0 < 38 by decide) scale_pos
    (show (0:ℤ) < 10^21 by norm_num) (rate_eq s R ▸ intensity_range)
    (act_test ha) (act_mul L) ?_
  intro i hi f M hf
  have h := check_bound den_pos (List.all_eq_true.mp hb i (List.mem_range.mpr hi)) hf
  change |(scale:ℝ)*act L f ((grid s).x i) - (grid s).dot ((scheme s R).vec i) f| ≤ _
  rw [node hi,act_raw,← Grid.rule_dot]
  exact h

end ThreeSat.Reference

