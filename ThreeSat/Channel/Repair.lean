module
public import ThreeSat.Channel.Bayes
import all ThreeSat.Channel.Bayes
@[expose] public section


/-! Correct the mean of each limiting experiment without altering the
limiting score or its fixed-point equations. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Channel

variable {T : Template} 

variable {α : Type} {l : Filter α} {U V W : α → T.Array}


theorem posterior_congr {I A : Type} {ν : Law I} {K L : I → Law A}
    (h : ∀ i, 0 < ν.atom i → K i = L i) : posterior ν K = posterior ν L := by
  have he : ν.joint K = ν.joint L :=
    Law.ext fun f => ν.E_congr_pos (fun i hi => by
      change (K i).E (fun y => f (i,y)) = (L i).E _
      rw [h i hi])
  change ((ν.joint K).map Prod.snd).map _ = ((ν.joint L).map Prod.snd).map _
  unfold after
  rw [he]

def repair (T : Template) (Q : T.Array) : Pair T.P where
  obs _ := T.Msg
  kernel b i := decoder (Q (b,T.P.f i)) i

theorem repair_eq (T : Template) (Q : T.Array) (u : T.Kind) :
    (repair T Q).messages u = posterior (T.P.refLaw u.2) (decoder (Q u)) := by
  apply posterior_congr
  intro i hi
  have he : T.P.f i = u.2 := by
    by_contra hn
    rw [T.P.refAtom,ind_false hn,zero_mul] at hi
    exact (lt_irrefl _ hi).elim
  change decoder (Q (u.1,T.P.f i)) i = _
  rw [he,Prod.mk.eta]

theorem repair_limit (h : T.FixedLimit l U) :
    Weak T l U (fun x => (repair T (U x)).messages) := by
  intro u ψ
  have he := tv_limit (P := fun x => T.bary (U x) u)
    (Q := fun _ => T.P.refLaw u.2) (l := l)
    (fun i => (tendsto_sub_nhds_zero_iff.mpr (h.bary u i)))
  have ha := he.const_mul (3*(ψ.lip+2))
  rw [mul_zero] at ha
  apply squeeze_zero_norm' _ ha
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [Real.norm_eq_abs,repair_eq]
  let Q := U x u
  let ν := T.P.refLaw u.2
  let K := decoder Q
  let g := after ν K
  have hh : |Q.E ψ.eval - Q.E (fun q => ψ.eval (g q))| ≤ ψ.lip * Q.E (fun q => q.tv (g q)) := by
    rw [← Law.E_sub,← Law.E_scale]
    exact (Q.E_abs _).trans (Q.E_mono fun q => ψ.diff q (g q))
  have hb := Q.bounded_diff (ν.bind K) zero_le_one (fun q => ψ.eval (g q)) (fun _ => ψ.bound _)
  have hc : Q.tv (ν.bind K) + Q.E (fun q => q.tv (g q)) ≤
      3 * (T.bary (U x) u).tv ν := close_decoder _ _
  refine ((abs_sub_le _ _ _).trans (add_le_add hh hb)).trans ?_
  nlinarith only [hc,ψ.nn,(Q.tv_range (ν.bind K)).1,
    Q.E_nonneg fun q => (q.tv_range (g q)).1]

theorem repair_fixed (h : T.FixedLimit l U) :
    T.FixedLimit l (fun x => (repair T (U x)).messages) where
  bary u i := by
    simp only [Pair.normalized]
    exact tendsto_const_nhds
  left k ψ := by
    simpa only [sub_sub_cancel,sub_zero] using
      (h.left k ψ).sub ((repair_limit h).gaps k ψ)
  right k ψ := by
    simpa only [sub_sub_cancel,sub_zero] using
      (h.right k ψ).sub ((repair_limit h).reverse.gaps k ψ)

end ThreeSat.Channel
