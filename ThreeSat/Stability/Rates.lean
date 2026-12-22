module
public import ThreeSat.Stability.Cap
import all ThreeSat.Stability.Cap
public import ThreeSat.Stability.Dual
import all ThreeSat.Stability.Dual
@[expose] public section


/-! Constants and elementary bounds for the stability operators. -/
noncomputable section

namespace ThreeSat.Stability

def β : ℝ := 12801/1000
def q : ℝ := 99/100
def geo (j : ℕ) := (1-γ^(j+1))/(1-γ)

theorem β_pos : 0 < β := by norm_num [β]
theorem q_pos : 0 < q := by norm_num [q]
theorem q_lt_one : q < 1 := by norm_num [q]
theorem γ_pos : 0 < γ := by norm_num [γ]
theorem γ_lt_one : γ < 1 := by norm_num [γ]
theorem a_pos : 0 < a := by norm_num [a]
theorem a_lt_one : a < 1 := by norm_num [a]

end ThreeSat.Stability
