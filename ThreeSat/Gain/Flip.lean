module
public import ThreeSat.Gain.Clause
import all ThreeSat.Gain.Clause
public import ThreeSat.Upper.Bound
import all ThreeSat.Upper.Bound
@[expose] public section


/-! The finite two-sign transform preserves calibration and converges
coefficient by coefficient under convergence of the generating functions. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Gain

open ThreeSat.Info

open ThreeSat.Path
open ThreeSat.Upper

def paired (i j : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  Info.flip (fun u v => Info.flip (f u v) i j) i j

def reassemble (G : ℝ → ℝ → ℝ) (z : Array2) (i j : ℕ) :=
  paired i j (fun u v m l => G (z u v) (z m l))

theorem paired_product (i j : ℕ) (z w : Array2) :
    paired i j (fun u v m l => z u v * w m l) = Info.flip z i j * Info.flip w i j := by
  simp_rw [paired,Info.flip,row_mul,row_mul']

theorem flip_E {Ω : Type} (P : Law Ω) (i j : ℕ) (z : Ω → Array2) :
    P.E (fun p => Info.flip (z p) i j) = Info.flip (fun u v => P.E (fun p => z p u v)) i j := by
  simp only [Info.flip,row,Law.E_sum,Law.E_scale]

theorem paired_E {Ω : Type} (P : Law Ω) (i j : ℕ) (z : Ω → ℕ → ℕ → ℕ → ℕ → ℝ) :
    P.E (fun p => paired i j (z p)) =
      paired i j (fun u v m l => P.E (fun p => z p u v m l)) := by
  simp only [paired,Info.flip,row,Law.E_sum,Law.E_scale]

theorem row_succ (f : ℕ → ℝ) (k : ℕ) :
    row (k+1) f = row k f - row k (fun i => f (i+1)) := by
  have hh (i : ℕ) : signedChoose (k+1) (i+1) = signedChoose k (i+1) - signedChoose k i := by
    rw [signedChoose,signedChoose,signedChoose,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring
  unfold row
  rw [sum_range_succ']
  simp_rw [hh,sub_mul,sum_sub_distrib]
  have he : ∑ i ∈ range (k+1+1), signedChoose k i * f i =
      ∑ i ∈ range (k+1), signedChoose k i * f i := by
    rw [sum_range_succ]
    simp [signedChoose]
  rw [sum_range_succ'] at he
  rw [← he]
  simp only [signedChoose,Nat.choose_zero_right,Nat.cast_one]
  ring

def Aligned (z : Array2) := ∀ j, z 1 j = z 0 (j+1)

theorem aligned_flip {z : Array2} (h : Aligned z) : Aligned (Info.flip z) := by
  intro j
  have hz (g : ℕ → ℝ) : row 0 g = g 0 := by simp [row,signedChoose]
  simp only [Info.flip,row_succ,hz,zero_add]
  rw [show z 1 = fun i => z 0 (i+1) from funext h]

theorem aligned_pair {z : Array2} (h : Aligned z) (G : ℝ → ℝ → ℝ) :
    Aligned (reassemble G z) := by
  intro j
  let f (i l : ℕ) := Info.flip (fun m t => G (z i l) (z m t))
  have ha (i l) : Aligned (f i l) :=
    aligned_flip (z := fun m t => G (z i l) (z m t)) (fun k => congrArg (G _) (h k))
  have he : Aligned (fun i l => f i l 1 j) := by
    intro l; simp only [f,h l]
  refine (aligned_flip he j).trans ?_
  exact congrArg (fun q => Info.flip q 0 (j+1))
    (show (fun i l => f i l 1 j) = (fun i l => f i l 0 (j+1)) from
      funext fun i => funext fun l => ha i l j)

theorem flip_limit {f : ℕ → Array2} {z : Array2}
    (h : ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (z i j))) (i j : ℕ) :
    Tendsto (fun n => Info.flip (f n) i j) atTop (𝓝 (Info.flip z i j)) :=
  row_limit (fun u => row_limit (h u) j) i

theorem reassemble_limit {G : ℕ → ℝ → ℝ → ℝ} {a : ℝ} (hg : Poisson G a)
    {f : ℕ → Array2} {z : Array2}
    (hf : ∀ n i j, Valid (f n i j))
    (h : ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (z i j))) (i j : ℕ) :
    Tendsto (fun n => reassemble (G n) (f n) i j)
      atTop (𝓝 (Info.flip (fun u v => exp (a*(z u v-1))) i j ^ 2)) := by
  let g (u v : ℕ) := exp (a*(z u v-1))
  rw [sq,← paired_product i j g g]
  unfold reassemble paired
  exact flip_limit (fun u v => flip_limit (fun m l =>
    hg (fun n => hf n u v) (fun n => hf n m l) (h u v) (h m l)) i j) i j

end ThreeSat.Gain
