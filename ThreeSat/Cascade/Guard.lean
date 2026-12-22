module
public import ThreeSat.Cascade.Schur
import all ThreeSat.Cascade.Schur
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind


open ThreeSat.Limit (atRate atH sizeD center)


theorem len_nn (n : ℕ) (x : Linear.Vec) : 0 ≤ len n x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem reduced_slack {m : ℕ} (hm : m ≤ 400) {f v : ℝ} (hf : f ≤ 9/10) (hv : 0 ≤ v) :
    small*err*v + (m*(10001*(small*err^2*v)))/(1-f) + small*(1/(R:ℝ))*v ≤
      guard*v := by
  have he : 1/10 ≤ 1-f := by linarith
  have hn : (m:ℝ) ≤ 400 := by exact_mod_cast hm
  have hu : (m*(10001*(small*err^2*v)))/(1-f) ≤
      400*(10001*(small*err^2*v))/(1/10) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hn (by positivity)) (by norm_num) he
  refine le_trans (add_le_add (add_le_add le_rfl hu) le_rfl) ?_
  norm_num [guard,err,small,first,R]
  linarith only [hv]

variable {m s : ℕ} {b : Band} {S V T Y Z : Mat}

theorem reduced_bound (hm : m ≤ 400) (h : Config b)
    (hv : ∀ i < small, ∀ j < small, |V i j-Y i j| ≤ err)
    (ht : ∀ i < small, ∀ j < m, |T i j-Z i j| ≤ err)
    (hs : ∀ i < small, ∀ j < small,
      |reducedForm m b Y Z i j-S i j| ≤ 1/(R:ℝ)) (x : Linear.Vec) :
    quad small V x + len m (applyT small T x)/(1-b.factor) ≤ quad small S x := by
  have he := near_quad hs x
  rw [reduced_quad,div_mul_eq_mul_div] at he
  have hu := div_le_div_of_nonneg_right (near_length ht x)
    (by linarith only [h.bound] : (0:ℝ) ≤ 1-b.factor)
  rw [add_div] at hu
  linarith only [he,hu,near_quad hv x,reduced_slack hm h.bound (len_nn small x)]

structure Approximates (m : ℕ) (b : Band) (V T S : Mat) : Prop where
  found : ∃ Y Z : Mat,
    (∀ i < small, ∀ j < small, |V i j-Y i j| ≤ err) ∧
    (∀ i < small, ∀ j < m, |T i j-Z i j| ≤ err) ∧
    (∀ i < small, ∀ j < small, |reducedForm m b Y Z i j-S i j| ≤ 1/(R:ℝ))

theorem schur {q p : Linear.Vec} {P R' : Mat}
    (hm : m ≤ 400) (h : Config b)
    (hp : Good m (fun i j => eye b.factor i j - mixedForm s p R' R' i j))
    (hq : ∀ l < s, q l ≤ p l)
    (ha : Approximates m b (mixedForm s q P P) (mixedForm s q P R') S)
    (x y : Linear.Vec) :
    weightedSum s q (fun l => applyT small P x l+applyT m R' y l) ≤
      quad small S x + len m y := by
  obtain ⟨Y,Z,hv,ht,hs⟩ := ha.found
  exact (condense (by linarith only [h.bound]) hp hq small P x y).trans
    (add_le_add (reduced_bound hm h hv ht hs x) le_rfl)

end ThreeSat.Cascade
