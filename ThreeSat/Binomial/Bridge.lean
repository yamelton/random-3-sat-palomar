module
public import ThreeSat.Binomial.Weak
import all ThreeSat.Binomial.Weak
@[expose] public section


/-! A pair of systems with identical Gram kernels has identical
mixed inner products on both weak closures. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

open MeasureTheory.Measure

structure Bridge (S I : Type) [MeasurableSpace S] where
  μ : Measure S
  v : I → S → ℂ
  w : I → ℕ → ℂ
  gv : ∀ i, Good μ (v i)
  gw : ∀ i, Good count (w i)
  gram : ∀ i j, test μ (v i) (fun z => conj (v j z)) =
    test count (w i) (fun n => conj (w j n))

namespace Bridge

variable {S J : Type} [MeasurableSpace S] {A : Bridge S J}
    {f g : S → ℂ} {a b : ℕ → ℂ}

structure Rep (A : Bridge S J) (f : S → ℂ) (a : ℕ → ℂ) : Prop where
  left : Good A.μ f
  right : Good count a
  eq : ∀ {g b}, Good A.μ g → Good count b →
    (∀ i, test A.μ (A.v i) g = test count (A.w i) b) →
      test A.μ f g = test count a b

theorem basis (A : Bridge S J) (i : J) : A.Rep (A.v i) (A.w i) :=
  ⟨A.gv i,A.gw i,fun _ _ he => he i⟩

theorem Rep.cross (h : A.Rep f a) (j : A.Rep g b) :
    test A.μ f (fun z => conj (g z)) = test count a (fun n => conj (b n)) := by
  apply h.eq j.left.conjugate j.right.conjugate
  intro i
  rw [conj_test A.μ,conj_test count]
  exact congrArg _ (j.eq (A.gv i).conjugate (A.gw i).conjugate (fun k => A.gram k i))

theorem Rep.norm (h : A.Rep f a) : size A.μ f = size count a := by
  simpa only [self_test,Complex.ofReal_inj] using h.cross h

theorem Rep.cancel (h : A.Rep f a) (j : A.Rep g b)
    (hc : ∀ i k, test A.μ (A.v i) (A.v k) = 0) : test A.μ f g = 0 := by
  have he (i : J) : test A.μ (A.v i) g = test count (A.w i) (fun _ => 0) := by
    rw [show test A.μ (A.v i) g = test A.μ g (A.v i) by simp [test,mul_comm],
      j.eq (A.gv i) (Good.zero count) (by intro k; rw [hc]; simp [test])]
    simp [test]
  rw [h.eq j.left (Good.zero count) he]; simp [test]

theorem Rep.sub (h : A.Rep f a) (j : A.Rep g b) :
    A.Rep (fun z => f z-g z) (fun n => a n-b n) := by
  refine ⟨h.left.sub j.left,h.right.sub j.right,?_⟩
  intro v u hv hu he
  have hh := h.eq hv hu he
  have hj := j.eq hv hu he
  simp only [test,sub_mul,integral_sub (h.left.prod hv) (j.left.prod hv),
    integral_sub (h.right.prod hu) (j.right.prod hu)] at hh hj ⊢
  rw [hh,hj]

theorem Rep.scale (h : A.Rep f a) (c : ℂ) :
    A.Rep (fun z => c*f z) (fun n => c*a n) := by
  refine ⟨h.left.scale c,h.right.scale c,?_⟩
  intro v u hv hu he
  have hh := h.eq hv hu he
  simp only [test,mul_assoc,integral_const_mul] at hh ⊢
  rw [hh]

theorem Rep.limit {F : ℕ → S → ℂ} {B : ℕ → ℕ → ℂ} {C : ℝ}
    (h : ∀ i, A.Rep (F i) (B i)) (hb : ∀ i, size count (B i) ≤ C)
    (hf : Measurable f) (hl : ∀ z, Tendsto (fun i => F i z) atTop (𝓝 (f z)))
    (ha : ∀ n, Tendsto (fun i => B i n) atTop (𝓝 (a n))) : A.Rep f a := by
  have hh (i : ℕ) := (h i).norm.le.trans (hb i)
  have hg := Good.limit (fun i => (h i).left) hh hf hl
  have hk := Good.limit (fun i => (h i).right) hb (measurable_of_countable a) ha
  refine ⟨hg,hk,?_⟩
  intro g b hw hq he
  exact tendsto_nhds_unique
    ((weak (fun i => (h i).left) hh hg hl hw).congr'
      (Eventually.of_forall fun i => (h i).eq hw hq he))
    (weak (fun i => (h i).right) hb hk ha hq)

end Bridge
end ThreeSat.Binomial
