module
public import ThreeSat.Binary.Ideal
import all ThreeSat.Binary.Ideal
@[expose] public section


/-! Total variation of the priors averaged over their common public data. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Binary

variable {Ω Γ Y : Type}


namespace Construction
open Plant ThreeSat.Path
variable (S : Scheme) (n : ℕ)


def edgeTV :=
  (S.pairs n).E fun k => (S.estimated n false k.2).E fun u =>
    (S.link n k).tv (edgePrior S n k u)

def siteTV :=
  (S.classes true n).E fun x => (asking S n x).E fun u =>
    (S.paint true n x).tv (sitePrior x u)

theorem edgeTV_le {B : ℝ} (hb : Bounded S B) :
    edgeTV S n ≤ S.linkErr n + S.spread false n * 5 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((S.estimate_cap true n).trans (hb.cap _)) (Law.E_nonneg _ fun _ =>
      Law.E_nonneg _ fun _ => abs_nonneg _)))
  rw [edgeTV,Scheme.linkErr,Frame.pairs,Law.E_prod,Law.E_prod,← Law.E_scale,← Law.E_add]
  apply Law.E_mono; intro x
  rw [Scheme.spread,← Law.E_mul,← Law.E_add]
  apply Law.E_mono; intro y
  rw [← Law.E_mul,← (S.estimated n false y).E_const ((S.link n (x,y)).tv _),← Law.E_add]
  apply Law.E_mono; intro u
  refine (Law.tv_triangle _ (S.fState true n x y) _).trans (add_le_add le_rfl ?_)
  rw [Law.tv_comm]
  exact edge_left _ _ _ _

theorem site_difference (a : Board) :
    (Network.iid a.ports (S.history false n)).E (fun t =>
      (asking S n (a,t)).E fun u =>
        discrepancy a.ports (S.guess false n t) (fun i => number false (u i))) =
      a.n*S.spread false n := by
  unfold asking Survey.discrepancy Survey.val Scheme.guess Network.iid
  refine Eq.trans (Law.E_congr _ fun t => Law.batch_sum (s := a.ports)
    (fun i => S.estimated n false (t i)) (fun i u =>
      |(S.estimate false n (t i)).val-(number false u).val|)) ?_
  rw [Law.batch_sum _ (fun _ x => (S.estimated n false x).E fun u =>
    |(S.estimate false n x).val - (number false u).val|),sum_const,nsmul_eq_mul,Board.ports,card_range]
  simp only [Scheme.spread,abs_sub_comm]

theorem site_inverse (a : Board) :
    (Network.iid a.ports (S.history false n)).E
      (fun t => inverse a.ports (S.guess false n t)) =
      (believed S n false).E invGap ^ a.n := by
  unfold Network.iid inverse Scheme.guess
  rw [Law.batch_prod _ _ (fun _ x => invGap (S.estimate false n x)),prod_const,
    Board.ports,card_range]
  rfl

theorem siteTV_le {B : ℝ} (hb : Bounded S B) {t : ℝ} (ht : 0 < t) :
    siteTV S n ≤ t*(2*(B*S.spread false n))+B/t+S.starErr true n := by
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show (S.vertex true).E (fun a => (a.n:ℝ)) ≤ B by
        exact (Law.E_mono _ fun (a : Board) => (power_controls a.n).1).trans (hb.usual _))
      (Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => abs_nonneg _)) (by norm_num)) ht.le)
    (div_le_div_of_nonneg_right (hb.usual true) ht.le)) le_rfl)
  rw [siteTV,Scheme.starErr,Frame.classes,Law.E_joint,Law.E_joint,← Law.E_mul,← Law.E_scale,
    ← Law.E_scale,← Law.E_div,← Law.E_add,← Law.E_add]
  apply Law.E_mono; intro a
  have he : (believed S n false).E invGap ^ a.n ≤ 5^a.n :=
    pow_le_pow_left₀ (Law.E_nonneg _ fun _ => (ip _).le)
      ((believed_cap _ _ _).trans (hb.cap _)) _
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right he ht.le)) le_rfl)
  rw [Bool.not_true,← site_difference,← site_inverse,← Law.E_scale,← Law.E_scale,← Law.E_div,
    ← Law.E_add,← Law.E_add]
  apply Law.E_mono; intro y
  rw [← Law.E_scale,← Law.E_scale,← (asking S n (a,y)).E_const (inverse _ _ / t),← Law.E_add,
    ← (asking S n (a,y)).E_const ((S.paint true n _).tv _),← Law.E_add]
  apply Law.E_mono; intro u
  rw [add_comm]
  refine (Law.tv_triangle _ (S.fitted true n (a,y)) _).trans (add_le_add le_rfl ?_)
  exact tuple_error (b := true) (a := a) (by simp [Good]) _ _ ht

theorem edgeTV_limit {r B τ : ℝ} {S : ℕ → Scheme} (h : Family S r B τ) :
    Vanishes (fun n => edgeTV (S n) n) :=
  (h.links.plus ((h.spread false).times 5)).le (fun _ => Law.E_nonneg _ fun _ =>
    Law.E_nonneg _ fun _ => (Law.tv_range _ _).1) (fun n => edgeTV_le _ n (h.bounded n))

theorem siteTV_limit {r B τ : ℝ} {S : ℕ → Scheme} (h : Family S r B τ) :
    Vanishes (fun n => siteTV (S n) n) :=
  Vanishes.sublinear_add B (((h.spread false).scale B).scale 2) (h.stars true)
    (fun _ => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => (Law.tv_range _ _).1)
    (fun _ ht => Eventually.of_forall fun n => siteTV_le _ n (h.bounded n) ht)

end Construction
end ThreeSat.Binary
