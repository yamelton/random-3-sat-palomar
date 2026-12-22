module
public import ThreeSat.Prior.Square
import all ThreeSat.Prior.Square
public import ThreeSat.Reference.Tensor
import all ThreeSat.Reference.Tensor
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Prior

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind ThreeSat.Tint


def trial (L : Phase.Panel) (k : ℕ) :=
  Quadrature.eval Reference.unit L (·^k) / (Reference.unit:ℝ)

structure Input (E : Experiment) (L : Phase.Panel) : Prop where
  upper : ∀ k : ℕ, 0 < k → E.b k ≤ 2/k
  close : ∀ k : ℕ, |E.b k^2-trial L k^2| ≤ 3/10^11

def Correct (E : Experiment) (P : PriorTable) :=
  ∀ pol : Bool, ∀ i < left.size, ∀ j < right.size,
    Holds (readAt P pol i j) (E.b (order pol i j)^2)

theorem mean (L : Phase.Panel) (m n : ℕ) {a : Box} {x : ℝ} (h : Holds a x) :
    Holds (Phase.blend (scaled L m) (raw L n) a)
      (x + Quadrature.eval Reference.unit L (·^(m+n))) := by
  induction L generalizing a x with
  | nil => simpa [raw,scaled,Phase.blend,Quadrature.eval]
  | cons p L ih =>
    have hv := rat p.1 (show 0<Reference.unit by norm_num [Reference.unit])
    have he := ih (h.add (((hv.pow m).scale p.2).mul (hv.pow n)))
    rw [eval_cons,pow_add,← add_assoc,← mul_assoc,mul_comm (p.2:ℝ)]
    exact he

theorem measured (L : Phase.Panel) (m n : ℕ) :
    Holds (combine (scaled L m) (raw L n)) (trial L (m+n)) := by
  have he := (mean L m n Enclosure.zero).div (show 0<Reference.unit by norm_num [Reference.unit])
  rw [zero_add] at he
  exact he

theorem nonneg (E : Experiment) (k : ℕ) : 0 ≤ E.b k :=
  (E.b_mean _).nonneg fun p => pow_nonneg (xr p).1 _

theorem table_entry (L : Phase.Panel) (N M : Nodes) (i j : ℕ) (hi : i < N.size)
    (hj : j < M.size) (pol : Bool) :
    let k := if pol then 1 else deg N i
    readAt (table L N M) pol i j =
      clamp (k+deg M j) (combine (scaled L k) (raw L (deg M j))) := by
  cases pol <;> simp only [table,readAt,if_true,Bool.false_eq_true,if_false,arr_lookup _ hi,
    arr_lookup _ hj,deg]

theorem correct {E : Experiment} {L : Phase.Panel} (h : Input E L) :
    Correct E (table L left right) := by
  intro pol i hi j hj
  have hu := order_pos pol hi j
  have he : order pol i j = (if pol then 1 else deg left i)+deg right j := by
    cases pol <;> simp [order,n,l,add_comm]
  rw [table_entry _ _ _ _ _ hi hj,← he]
  exact clamp_ok hu (by rw [he]; exact measured _ _ _) (nonneg _ _) (h.upper _ hu) (h.close _)

end ThreeSat.Prior
