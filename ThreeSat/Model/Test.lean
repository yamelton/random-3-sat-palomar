module
public import ThreeSat.Model.Forecast
import all ThreeSat.Model.Forecast
@[expose] public section


/-!
Test functions for the fixed point argument. A sample law on
posterior vectors may be represented by any finite observation law
and a map from observations to vectors. We keep track separately of
changes to that law and to the map.
-/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def assemble {A : Type} (P : T.Kind → Law A) (m : A → T.Msg) : T.Array :=
  fun u => (P u).map m

def samplingCost {A : Type} (P Q : T.Kind → Law A) (m n : A → T.Msg) :=
  ∑ u, ((P u).tv (Q u) + (P u).E (fun x => (m x).tv (n x)))

theorem sampling_part {A : Type} (P Q : T.Kind → Law A) (m n : A → T.Msg) (u : T.Kind) :
    (P u).tv (Q u) + (P u).E (fun x => (m x).tv (n x)) ≤ T.samplingCost P Q m n :=
  single_le_sum (f := fun u => (P u).tv (Q u) + (P u).E (fun x => (m x).tv (n x)))
    (fun _ _ => add_nonneg (Law.tv_range _ _).1
      (Law.E_nonneg _ fun _ => (Law.tv_range _ _).1)) (mem_univ u)

theorem sampling_nn {A : Type} (P Q : T.Kind → Law A) (m n : A → T.Msg) :
    0 ≤ T.samplingCost P Q m n :=
  sum_nonneg fun _ _ => add_nonneg (Law.tv_range _ _).1
      (Law.E_nonneg _ fun _ => (Law.tv_range _ _).1)

structure Regular (F : T.Array → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  bound : ∀ Q, |F Q| ≤ C
  diff : ∀ {A : Type} (P Q : T.Kind → Law A) (m n : A → T.Msg),
    |F (T.assemble P m) - F (T.assemble Q n)| ≤ C * T.samplingCost P Q m n

variable {T} {F G : T.Array → ℝ} {C D : ℝ}

def Smooth (T : Template) (F : T.Array → ℝ) := ∃ C, T.Regular F C

theorem Regular.sub (h : T.Regular F C) (k : T.Regular G D) :
    T.Regular (fun Q => F Q - G Q) (C+D) := by
  refine ⟨add_nonneg h.nn k.nn,fun Q => (abs_sub _ _).trans (add_le_add (h.bound Q) (k.bound Q)),?_⟩
  intro A P Q m n
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.diff P Q m n) (k.diff P Q m n))

theorem Regular.scale (h : T.Regular F C) (a : ℝ) :
    T.Regular (fun Q => a*F Q) (|a| * C) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn,?_,?_⟩
  · intro Q
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound _) (abs_nonneg _)
  · intro A P Q m n
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.diff P Q m n) (abs_nonneg _)

theorem Regular.total {ι : Type} (s : Finset ι) {F : ι → T.Array → ℝ} {C : ι → ℝ}
    (h : ∀ i, T.Regular (F i) (C i)) : T.Regular (fun Q => ∑ i ∈ s, F i Q) (∑ i ∈ s, C i) := by
  refine ⟨sum_nonneg fun i _ => (h i).nn,?_,?_⟩
  · intro Q
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h i).bound _)
  · intro A P Q m n
    rw [← sum_sub_distrib,sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h i).diff P Q m n)

theorem Smooth.sub (hf : T.Smooth F) (hg : T.Smooth G) :
    T.Smooth (fun Q => F Q - G Q) :=
  ⟨_,hf.choose_spec.sub hg.choose_spec⟩
theorem Smooth.scale (hf : T.Smooth F) (a : ℝ) : T.Smooth (fun Q => a*F Q) :=
  ⟨_,hf.choose_spec.scale a⟩
theorem Smooth.total {ι : Type} (s : Finset ι) {F : ι → T.Array → ℝ}
    (h : ∀ i, T.Smooth (F i)) : T.Smooth (fun Q => ∑ i ∈ s, F i Q) :=
  ⟨_,Regular.total s (fun i => (h i).choose_spec)⟩

theorem Test.smooth (ψ : T.Test) (u : T.Kind) :
    T.Smooth (fun Q => (Q u).E ψ.eval) := by
  have hn := ψ.nn
  refine ⟨ψ.lip+2,?_,?_,?_⟩
  · positivity
  · intro Q
    exact (Law.E_abs _ _).trans <| Law.E_le _ fun q _ =>
      (ψ.bound q).trans (by linarith)
  · intro A P Q m n
    have H := (P u).bounded_diff (Q u) zero_le_one (ψ.eval ∘ n) (fun _ => ψ.bound _)
    have h₁ : |(P u).E (ψ.eval ∘ m) - (P u).E (ψ.eval ∘ n)| ≤
        ψ.lip * (P u).E (fun x => (m x).tv (n x)) := by
      rw [← Law.E_sub,← Law.E_scale]
      exact (Law.E_abs _ _).trans (Law.E_mono _ fun _ => ψ.diff _ _)
    refine ((abs_sub_le _ _ _).trans (add_le_add h₁ H)).trans ?_
    have he := T.sampling_part P Q m n u
    have hm := (P u).E_nonneg (fun x => ((m x).tv_range (n x)).1)
    nlinarith only [he,hn,hm,(Law.tv_range (P u) (Q u)).1]


end Template
end ThreeSat.Model
