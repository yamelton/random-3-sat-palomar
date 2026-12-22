module
public import ThreeSat.Channel.Round
import all ThreeSat.Channel.Round
@[expose] public section


/-! Test-function convergence implies convergence after any fixed
finite quantization and hence for all uniformly stable scores. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Channel

variable {T : Template} 

variable {α : Type} {l : Filter α} {U V W : α → T.Array}


def Weak (T : Template) (l : Filter α) (U V : α → T.Array) :=
  ∀ u (ψ : T.Test), Tendsto (fun z => (U z u).E ψ.eval - (V z u).E ψ.eval) l (𝓝 0)

def Stable (T : Template) (F : T.Array → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
  ∀ {A : Type} (P Q : T.Kind → Law A) (m n : A → T.Msg),
    |F (T.assemble P m) - F (T.assemble Q n)| ≤ ε + C*T.samplingCost P Q m n

theorem of_smooth {F : T.Array → ℝ} (h : T.Smooth F) : Stable T F := by
  intro ε he
  obtain ⟨C,hC⟩ := h
  exact ⟨C,hC.nn,fun {_} P Q m n => (hC.diff P Q m n).trans (le_add_of_nonneg_left he.le)⟩

theorem tv_limit {Ω : Type} [Fintype Ω] {P Q : α → Law Ω}
    (h : ∀ i, Tendsto (fun z => (P z).atom i - (Q z).atom i) l (𝓝 0)) :
    Tendsto (fun z => (P z).tv (Q z)) l (𝓝 0) := by
  have he := (tendsto_finset_sum univ (fun i _ => (h i).abs)).div_const 2
  simp only [abs_zero,sum_const_zero,zero_div] at he
  refine he.congr ?_
  intro z
  rw [← Law.tv_sum _ _ (subset_univ _) (subset_univ _),mul_div_cancel_left₀ _ (by norm_num)]

namespace Cover
variable {r : ℝ} (C : Cover T r)

def bins (Q : T.Array) (u : T.Kind) := (Q u).bind C.choose
def round (Q : T.Array) : T.Array := T.assemble (C.bins Q) Subtype.val
def pair (Q : T.Array) (u : T.Kind) := (Q u).joint C.choose

theorem fst (Q : T.Array) : T.assemble (C.pair Q) Prod.fst = Q :=
  funext fun _ => Law.joint_fst _ _
theorem snd (Q : T.Array) :
    T.assemble (C.pair Q) (fun z => z.2.val) = C.round Q := rfl

theorem cost (Q : T.Array) :
    T.samplingCost (C.pair Q) (C.pair Q) Prod.fst (fun x => x.2.val) ≤
      Fintype.card T.Kind * r := by
  rw [Template.samplingCost]
  have hi (u : T.Kind) : (C.pair Q u).E (fun x => x.1.tv x.2.val) ≤ r := by
    rw [pair,Law.E_joint]
    exact Law.E_le _ fun q _ => Law.E_le _ fun p hp => C.spread q p hp
  simpa only [Law.tv_self,zero_add,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun u _ => hi u)

theorem agree (h : Weak T l U V) :
    Tendsto (fun z => T.samplingCost (C.bins (U z)) (C.bins (V z)) Subtype.val Subtype.val)
      l (𝓝 0) := by
  have hi (u : T.Kind) : Tendsto (fun z => (C.bins (U z) u).tv (C.bins (V z) u)) l (𝓝 0) :=
    tv_limit fun i => h u (C.test i)
  simpa only [Template.samplingCost,Law.tv_self,Law.E_const,add_zero,sum_const_zero] using
    tendsto_finset_sum univ (fun u _ => hi u)

end Cover

namespace Weak
theorem refl (T : Template) (l : Filter α) (U : α → T.Array) : Weak T l U U :=
  fun _ _ => by simp only [sub_self]; exact tendsto_const_nhds

theorem symm (h : Weak T l U V) : Weak T l V U := by
  intro u ψ
  simpa only [neg_sub,neg_zero] using (h u ψ).neg

theorem trans (h : Weak T l U V) (g : Weak T l V W) : Weak T l U W := by
  intro u ψ
  simpa only [sub_add_sub_cancel,zero_add] using (h u ψ).add (g u ψ)

theorem stable (h : Weak T l U V) {F : T.Array → ℝ} (hf : Stable T F) :
    Tendsto (fun z => F (U z) - F (V z)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,hK,hf⟩ := hf (ε/6) (by positivity)
  have hc : Continuous (fun r : ℝ => K*(Fintype.card T.Kind * r)) := by fun_prop
  have hu : ∀ᶠ r in 𝓝[>] (0:ℝ), K*(Fintype.card T.Kind * r) < ε/8 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using
      (show 0 < ε/8 by positivity)))
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and hu).exists
  obtain ⟨s,hs⟩ := net T.P.I (half_pos hr)
  let C : Cover T r := ⟨hr,s,hs⟩
  have ha (Q : T.Array) : |F Q - F (C.round Q)| ≤ ε/6 + ε/8 := by
    have hh := hf (C.pair Q) (C.pair Q) Prod.fst (fun x => x.2.val)
    rw [C.fst,C.snd] at hh
    exact hh.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (C.cost Q) hK).trans hr'.le))
  have hg := (C.agree h).const_mul K
  rw [mul_zero] at hg
  filter_upwards [hg.eventually (gt_mem_nhds (by positivity : 0 < ε/8))] with z hz
  have hb : |F (C.round (U z)) - F (C.round (V z))| ≤ ε/6 + ε/8 :=
    (hf (C.bins (U z)) (C.bins (V z)) Subtype.val Subtype.val).trans (add_le_add le_rfl hz.le)
  rw [Real.dist_eq,sub_zero]
  have hv := ha (V z)
  rw [abs_sub_comm] at hv
  linarith only [he,ha (U z),hv,hb,abs_sub_le (F (U z)) (F (C.round (U z))) (F (V z)),
    abs_sub_le (F (C.round (U z))) (F (C.round (V z))) (F (V z))]

end Weak
end ThreeSat.Channel
