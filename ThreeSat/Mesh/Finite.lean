module
public import ThreeSat.Mesh.Test
import all ThreeSat.Mesh.Test
@[expose] public section


/-! Any finite selection of the rows can be used to lower bound a
nonnegative integral. The upper estimate applies the same argument to
the difference from a majorant. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mesh

open ThreeSat.Spectrum

abbrev Pick := ℕ × ℤ
def sample (D : ℝ) (f : ℕ → ℝ → ℝ) (i : Pick) := f i.1 (abscissa D i.2) / D
def partialSum (D : ℝ) (f : ℕ → ℝ → ℝ) (S : Finset Pick) := ∑ i ∈ S, sample D f i

variable {D : ℝ} {a b e v : ℝ}

theorem Rule.partial_le {f : ℝ → ℝ} (h : Rule D f e)
    (hp : ∀ i, 0 ≤ f (abscissa D i)/D) (I : Finset ℤ) :
    ∑ i ∈ I, f (abscissa D i)/D ≤ (∫ x, f x) + e :=
  (sum_le_hasSum I (fun i _ => hp i) h.sums.hasSum).trans
    (by have hw := (abs_le.mp h.close).2; unfold mesh at hw; linarith)

theorem Rule.sub {f g : ℝ → ℝ} (h : Rule D f e) (j : Rule D g v) :
    Rule D (fun x => f x-g x) (e+v) := by
  refine ⟨h.ints.sub j.ints,by simpa only [sub_div] using h.sums.sub j.sums,?_⟩
  have he := abs_le.mp h.close
  have hj := abs_le.mp j.close
  unfold mesh at *
  simp_rw [sub_div]
  rw [h.sums.tsum_sub j.sums,integral_sub h.ints j.ints]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

structure Tested (D : ℝ) (f : ℕ → ℝ → ℝ) (a e : ℝ) : Prop where
  proof : ∃ ε : ℕ → ℝ, (∀ j, Rule D (f j) (ε j)) ∧
    HasSum (fun j => ∫ x, f j x) a ∧ ∃ x ≤ e, HasSum ε x

namespace Tested
variable {f g : ℕ → ℝ → ℝ}

theorem sub (hf : Tested D f a e) (hg : Tested D g b v) :
    Tested D (fun j x => f j x-g j x) (a-b) (e+v) := by
  obtain ⟨ε,h,hs,u,hu,he⟩ := hf.proof
  obtain ⟨δ,k,ks,w,hw,hk⟩ := hg.proof
  exact ⟨fun j => ε j+δ j,fun j => (h j).sub (k j),
    (hs.sub ks).congr_fun fun j => integral_sub (h j).ints (k j).ints,
    u+w,add_le_add hu hw,he.add hk⟩

theorem lower (hf : Tested D f a e) (hp : ∀ i, 0 ≤ sample D f i) (S : Finset Pick) :
    partialSum D f S ≤ a+e := by
  obtain ⟨ε,h,hs,u,hu,he⟩ := hf.proof
  let I := S.image Prod.fst
  let J := S.image Prod.snd
  have hh : S ⊆ I ×ˢ J := fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
  apply (sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => hp i)).trans
  rw [sum_product]
  have hw (j : ℕ) (X : Finset ℤ) := (h j).partial_le (fun i => hp (j,i)) X
  apply (sum_le_sum (s:=I) fun j _ => hw j J).trans
  apply le_trans _ (add_le_add_right hu a)
  exact sum_le_hasSum I (fun j _ => by simpa using hw j ∅) (hs.add he)

theorem upper (hf : Tested D f a e) (hg : Tested D g b v)
    (hp : ∀ i, sample D f i ≤ sample D g i) (S : Finset Pick) :
    a ≤ partialSum D f S + b - partialSum D g S + (e+v) := by
  have hw := (hg.sub hf).lower (fun i => by
    simpa [sample,sub_div] using sub_nonneg.mpr (hp i)) S
  simp only [partialSum,sample,sub_div,sum_sub_distrib] at *
  linarith only [hw]

theorem band {X : Type} [MeasurableSpace X] {B : Band X} {g : X → ℝ} (hm : Measurable g)
    (hi : Integrable g B.law) {ε : ℕ → ℝ}
    (ht : ∀ j, Rule D (fun t => B.weight j t * g (B.loc j t)) (ε j))
    (hs : HasSum ε e) (he : e ≤ v) :
    Tested D (fun j t => B.weight j t * g (B.loc j t)) (∫ x, g x ∂B.law) v :=
  ⟨ε,ht,(hasSum_integral_measure (μ:=B.row) hi).congr_fun
    (fun j => (B.row_eval j hm).symm),e,he,hs⟩

end Tested
end ThreeSat.Mesh
