module
public import ThreeSat.Survey.Continuity
import all ThreeSat.Survey.Continuity
@[expose] public section


/-! Marginal correction and passing to conditional means have controlled cost. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path

theorem edge_tv (b : Bool) (x y p : Rate) :
    (edge b x p).tv (edge b y p) ≤ |x.val-y.val| * invGap p := by
  let f := (edge b x p).chooseTest (edge b y p)
  let r := p.val*f (into b)+(1-p.val)*f .C
  have hf (s : State) : Valid (f s) := Law.test_range _ _ _
  have hr : Valid r := by
    have hh := ok_mean (Scale.coin p) (fun u => hf (if u then into b else .C))
    simpa [Scale.coin_E (rate_valid _)] using hh
  have hp := sub_pos.mpr p.2.2
  have hx := gap_pos x p
  have hy := gap_pos y p
  change (edge b x p).E f - (edge b y p).E f ≤ _
  have he : (edge b x p).E f - (edge b y p).E f =
      (x.val-y.val)*(f (out b)-r)*((1-p.val)/(gap x p * gap y p)) := by
    rw [edge_E,edge_E]
    field_simp
    unfold gap r
    ring
  have hb (t : Rate) : 1-p.val ≤ gap t p :=
    sub_le_sub_left (mul_le_of_le_one_left p.2.1 t.2.2.le) _
  have hh : (1-p.val)/(gap x p * gap y p) ≤ invGap p := by
    rw [invGap,← one_div,div_le_div_iff₀ (mul_pos hx hy) hp,one_mul]
    exact mul_le_mul (hb _) (hb _) hp.le hx.le
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (div_pos hp (mul_pos hx hy))]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (ok_dist (hf _) hr).2)
    hh (div_pos hp (mul_pos hx hy)).le (abs_nonneg _)

theorem edge_left (b : Bool) (p x y : Rate) :
    (edge b p x).tv (edge b p y) ≤ |x.val-y.val| * invGap p := by
  rw [← edge_flip b x p,← edge_flip b y p]
  exact edge_tv _ _ _ _

theorem edge_both (b : Bool) (x y p q : Rate) :
    (edge b x p).tv (edge b y q) ≤
    |x.val-y.val| * invGap p + |p.val-q.val| * invGap y :=
  (Law.tv_triangle _ (edge b y p) _).trans (add_le_add (edge_tv _ _ _ _) (edge_left _ _ _ _))

theorem inv_plane (x y : Rate) :
    invGap x + (y.val-x.val)/(1-x.val)^2 ≤ invGap y := by
  have hx := sub_pos.mpr x.2.2
  have hy := sub_pos.mpr y.2.2
  unfold invGap
  field_simp
  nlinarith only [sq_nonneg (x.val-y.val)]

namespace Scheme
variable (S : Scheme)

def cap (b : Bool) := (S.pool b).E invGap
def shift (b : Bool) (x : Rate) :=
  (S.L.kernel b x).E (fun y => |x.val-y.val|)
def drift (b : Bool) :=
  (S.tip b).E fun v => (Network.iid v.rest (S.pool (!b))).E fun p =>
    S.shift b (send b v p)

theorem estimate_cap (b : Bool) (n : ℕ) :
    (S.history b n).E (fun t => invGap (S.estimate b n t)) ≤ S.cap b := by
  rw [cap,← S.latent_pool b n,Law.E_bind]
  apply Law.E_mono
  intro t
  let x := S.estimate b n t
  refine le_trans (le_of_eq ?_) (Law.E_mono _ (inv_plane x))
  rw [Law.E_add,Law.E_const,Law.E_div,Law.E_sub,Law.E_const]
  change invGap x = invGap x + (x.val-x.val)/_
  rw [sub_self,zero_div,add_zero]

theorem totalBill_le (b : Bool) : S.totalBill b ≤ S.drift b * S.cap (!b) := by
  rw [drift,← Law.E_mul]
  apply Law.E_mono_pos
  intro v hv
  rw [Network.iid,Law.E_isolate _ (S.tip_pos hv).2,← Law.E_mul]
  apply Law.E_mono
  intro p
  unfold cap
  rw [← Law.E_scale]
  apply Law.E_mono
  intro z
  refine (S.L.bill_le _ _ _).trans ?_
  rw [raw,send_update,Function.update_self,shift,← Law.E_mul]
  exact Law.E_mono _ fun _ => edge_tv _ _ _ _

theorem drift_nn (b : Bool) : 0 ≤ S.drift b :=
  Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => abs_nonneg _

theorem cap_nn (b : Bool) : 0 ≤ S.cap b := Law.E_nonneg _ fun _ => (ip _).le
theorem dev_nn (b : Bool) (n : ℕ) : 0 ≤ S.deviation b n :=
  Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => abs_nonneg _

theorem row_inverse (b : Bool) (n : ℕ) (s : Finset ℕ) :
    (S.sample b n s).E (fun z => inverse s z.2) = S.cap b ^ s.card := by
  have he := congrArg (fun P => Law.E P (inverse s)) (S.sample_pool b n s)
  refine he.trans ?_
  refine (Law.batch_prod s (fun _ => S.pool b) (fun _ x => invGap x)).trans ?_
  rw [prod_const]; rfl

theorem row_discrepancy (b : Bool) (n : ℕ) (s : Finset ℕ) :
    (S.sample b n s).E (fun z => discrepancy s z.2 (S.guess b n z.1)) =
      s.card * S.deviation b n := by
  rw [S.sample_eq,Law.E_map,Network.iid]
  unfold discrepancy guess val
  rw [Law.batch_sum _ (fun _ (z : Hist × Rate) => |z.2.val-(S.estimate b n z.1).val|),
    sum_const,nsmul_eq_mul]
  rfl

end Scheme
end ThreeSat.Survey
