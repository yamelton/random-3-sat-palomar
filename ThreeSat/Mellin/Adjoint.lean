module
public import ThreeSat.Mellin.Pairing
import all ThreeSat.Mellin.Pairing
public import ThreeSat.Blind.Relation
import all ThreeSat.Blind.Relation
@[expose] public section


/-! An exact formula for the linear correction in terms of the
posterior update. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


def step (E D : Experiment) (m : Index) := E.c (m.1+2) m.2 - D.c (m.1+2) m.2

theorem step_bound (E D : Experiment) (m : Index) : |step E D m| ≤ 1 := by
  have ha := E.c_range (m.1+2) m.2
  have hb := D.c_range (m.1+2) m.2
  unfold step
  exact abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩

theorem merge_conv (G E : Experiment) (n k : ℕ) :
    (merge G E).c n k = conv (Info.flip G.c) E.c n k := by
  have hh : Info.flip (Info.flip (merge G E).c) n k = (merge G E).c n k :=
    ((mean_flip (merge G E).flip_mean n k).congr (g := Info.mixed n k)
      (fun p => flip_flip_pow n k (X p) (x p))).eq.symm
  rw [← hh,show Info.flip (merge G E).c = fun i j =>
    Info.flip G.c i j * Info.flip E.c i j from funext fun _ => funext (merge_flip _ _ _)]
  rfl

variable {E D G : Experiment} {P : Process}

theorem merge_step (G : Experiment) (h : E.Calibrated) (d : D.Calibrated)
    (hp : E.prior = D.prior) (m : Index) :
    (merge G E).deficit m.1 m.2 - (merge G D).deficit m.1 m.2 =
      -push G (step E D) m := by
  have hz (k : ℕ) : E.c 0 k = D.c 0 k := by
    rw [E.c_zero,D.c_zero,Experiment.b,Experiment.b,hp]
  have ho (k : ℕ) : E.c 1 k = D.c 1 k := by
    rw [h,d,Experiment.b,Experiment.b,hp]
  have hw (i : ℕ) := (conv_mean G E i m.2).sub (conv_mean G D i m.2)
  have he := (hw 1).sub (hw (m.1+2))
  have hh := (push_mean G (step E D) m).scale (-1)
  simp only [Experiment.deficit,merge_conv]
  rw [sub_sub_sub_comm]
  refine he.eq.symm.trans (Eq.trans ?_ (hh.eq.trans (neg_one_mul _)))
  apply integral_congr_ae
  filter_upwards with p
  rw [same E.c D.c hz ho,sub_self,zero_sub,neg_one_mul,
    shifted (Nat.lt_succ_self m.1) (Nat.lt_succ_self m.2) E.c D.c hz ho p]
  rfl

theorem diff_term (g : G.Calibrated) (hg : G.prior = P.data.μ.map lack)
    (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) :
    HasSum (fun m => (update g hg).remaining m * step E D m)
      (bilinear (merge G D) G - bilinear (merge G E) G) := by
  have hv := step_bound E D
  have hw := adjoint g hg hv
  have ht := (bilinear_sum (merge G D) G).sub (bilinear_sum (merge G E) G)
  have he := hw.unique (ht.congr_fun (g:=fun m => G.remaining m * push G (step E D) m)
    (fun m => by rw [← mul_sub,← neg_sub,merge_step G h d hp,neg_neg]))
  rw [← he]
  exact (rem_summable _ hv).hasSum

end ThreeSat.Mellin

