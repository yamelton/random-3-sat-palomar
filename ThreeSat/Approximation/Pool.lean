module
public import ThreeSat.Approximation.Column
import all ThreeSat.Approximation.Column
public import ThreeSat.Upper.Round
import all ThreeSat.Upper.Round
@[expose] public section


/-! A finite law of incoming messages with the right limit and
uniformly integrable first inverse gap. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation


open OAI.FixedClauseThreshold.Computability Path

def meshPoint (n : ℕ) (i : Fin (n+1)) : Rate :=
  ⟨Upper.point n i,(Upper.point_unit n i).1,
    (div_lt_one (by positivity)).mpr (by exact_mod_cast i.isLt)⟩

variable (T : Process)

def sample (n : ℕ) := Law.ofFinite (Upper.grid T.data.ν n).law (meshPoint n)

def supply (n : ℕ) (b : Bool) := if b then sample T n else productLaw (sample T n)

theorem sample_moment (i : ℕ) : Tendsto (fun n => (sample T n).E (fun p => p.val^i))
    atTop (𝓝 (Stability.moment T.data.ν i)) := Upper.moment_limit _ _

theorem supply_limit (b : Bool) :
    Limit (fun n => supply T n b) (incoming T b) := by
  have hh : Limit (sample T) T.data.ν := Weak.messages (sample_moment T)
  cases b
  · exact product_limit hh
  · exact hh

theorem sample_cap (n : ℕ) : (sample T n).E invGap ≤ 14/3 := by
  have he := finitePushforward_expect T.data.ν (Upper.index n) (Upper.index_measurable n)
    (fun i => invGap (meshPoint n i))
  refine he.trans_le ((integral_mono (bounded_finite_observable T.data.ν (Upper.index n)
    (Upper.index_measurable n) (fun i => invGap (meshPoint n i))) T.data.finite ?_).trans T.data.inv)
  intro x
  exact inv_anti₀ (sub_pos.mpr x.2.2) (sub_le_sub_left (Upper.point_le _ _) _)

theorem supply_cap (n : ℕ) (b : Bool) : (supply T n b).E invGap ≤ 5 := by
  have he := (sample_cap T n).trans (show (14:ℝ)/3 ≤ 5 by norm_num)
  cases b
  · exact (product_cap _).trans he
  · exact he

def width (T : Process) := 2*(T.rate:ℝ)

theorem half : width T/2 = T.rate := by unfold width; ring

variable (h : 0 < width T)

def output (n : ℕ) (b : Bool) :=
  Binary.fire (frame h n) b (supply T n (!b))

theorem out_limit (b : Bool) :
    Limit (fun n => output T h n b) (incoming T b) := by
  cases b
  · simpa only [output,Bool.not_false,column_law] using! supply_limit T false
  · exact output_limit h (half T) (supply_limit T false)

end ThreeSat.Approximation

