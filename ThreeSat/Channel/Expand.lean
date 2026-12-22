module
public import ThreeSat.Channel.Send
import all ThreeSat.Channel.Send
public import ThreeSat.Channel.Delta
import all ThreeSat.Channel.Delta
public import ThreeSat.Channel.Repair
import all ThreeSat.Channel.Repair
@[expose] public section


/-! Any fixed number of generations may be exposed before estimating
the cost. No compactness or choice of a limiting posterior array is needed. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Channel

variable {T : Template} 


def join {P : Palette} {A B : Type} (L : P.I → Law A) (R : P.I → Law B) : Pair P where
  obs
    | true => A
    | false => B
  kernel
    | true => L
    | false => R

def step (T : Template) (K : Pair T.P) : Pair T.P :=
  join (P := T.P) (send T K) (send T.flip K.reverse)

def expand (T : Template) (n m : ℕ) (K : Pair T.P) : Pair T.P :=
  join (P := T.P) (((step T)^[n] K).kernel true) (((step T)^[m] K).kernel false)

variable {α : Type} {l : Filter α} {U : α → T.Array} {K : α → Pair T.P}

theorem one (h : T.FixedLimit l (fun z => (K z).messages)) :
    Weak T l (fun z => (K z).messages) (fun z => (step T (K z)).messages) := by
  rintro ⟨b,k⟩ ψ
  have hp := (T.P.pos k).ne'
  cases b
  · let ψ' : T.flip.Test := ⟨ψ.eval,ψ.lip,ψ.nn,ψ.bound,ψ.diff⟩
    have hh := (h.right k ψ').div_const (T.P.mass k)
    rw [zero_div] at hh
    refine hh.congr fun z => ?_
    erw [Template.gap,← Pair.reverse_messages,← update_send]
    exact (by erw [← mul_sub]; exact mul_div_cancel_left₀ _ hp)
  · have hh := (h.left k ψ).div_const (T.P.mass k)
    rw [zero_div] at hh
    refine hh.congr fun z => ?_
    rw [Template.gap,← update_send,← mul_sub,mul_div_cancel_left₀ _ hp]
    rfl

theorem rebase (h : T.FixedLimit l U) (w : Weak T l U (fun z => (K z).messages)) :
    T.FixedLimit l (fun z => (K z).messages) where
  bary u i := by
    simp only [Pair.normalized]
    exact tendsto_const_nhds
  left k ψ := by simpa only [sub_sub_cancel,sub_zero] using (h.left k ψ).sub (w.gaps k ψ)
  right k ψ := by
    simpa only [sub_sub_cancel,sub_zero] using (h.right k ψ).sub (w.reverse.gaps k ψ)

theorem iterate (h : T.FixedLimit l (fun z => (K z).messages)) (n : ℕ) :
    Weak T l (fun z => (K z).messages) (fun z => ((step T)^[n] (K z)).messages) := by
  induction n with
  | zero => exact Weak.refl _ _ _
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.trans (one (rebase h ih))

theorem levels (h : T.FixedLimit l (fun z => (K z).messages)) (n m : ℕ) :
    Weak T l (fun z => (K z).messages) (fun z => (expand T n m (K z)).messages) := by
  rintro ⟨b,k⟩ ψ
  cases b
  · exact iterate h m (false,k) ψ
  · exact iterate h n (true,k) ψ

theorem expanding (h : T.FixedLimit l U) (n m : ℕ) :
    Tendsto (fun z => T.delta (U z) - value T (expand T n m (repair T (U z)))) l (𝓝 0) := by
  simp_rw [← delta]
  exact ((repair_limit h).trans (levels (repair_fixed h) n m)).delta

def Bound (T : Template) (D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ n m : ℕ, ∀ K : Pair T.P, value T (expand T n m K) ≤ D+ε

theorem Bound.fixed {D : ℝ} (h : Bound T D) : T.FixedBound D := by
  intro l _ hl δ hδ
  obtain ⟨n,m,hm⟩ := h (δ/2) (half_pos hδ)
  filter_upwards [(expanding hl n m).eventually (gt_mem_nhds (half_pos hδ))] with Q hQ
  simp only [id_eq] at hQ
  linarith only [hQ,hm (repair T Q)]

end ThreeSat.Channel
