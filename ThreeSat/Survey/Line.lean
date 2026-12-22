module
public import ThreeSat.Survey.Balance
import all ThreeSat.Survey.Balance
@[expose] public section


/-! Marginal correction is charged in total variation only at one
star, before the comparison of exteriors. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open Function

def exposure (b : Bool) (u : Inside) (z : Rate) :=
  (edge b (number b u) z).joint (step b u)

def copyAt (v : Focus) (t : Row Hist) (c : Configuration) :=
  (c v.root,pointed v t c)

theorem exposure_eq {b : Bool} {u : Inside} (h : Ready b u.v) (z : Rate) :
    exposure b u z =
      (tuple b u.v.board (update u.p u.v.root z)).map (copyAt u.v u.t) := by
  apply Law.ext
  intro f
  symm
  refine (tuple_edge h (update u.p u.v.root z) (fun s c => f (s,pointed u.v u.t c))).trans ?_
  rw [send_update,update_self,exposure,Law.E_joint,number]
  apply Law.E_congr
  intro s
  rw [response_congr (v := u.v) (p := update u.p u.v.root z) (q := u.p)
    (fun _ hi => update_of_ne (Focus.other hi) _ _)]
  rfl

namespace Scheme
variable (S : Scheme)

def guide (b : Bool) (n : ℕ) (x : Hist) (z : Rate) :=
  (S.insideAt b n x).bind fun u => exposure b u z
def ideal (b : Bool) (n : ℕ) (x y : Hist) :=
  (S.latent (!b) n y).bind (S.guide b n x)
def mismatch (b : Bool) (n : ℕ) (x y : Hist) :=
  ((S.build n).line b x y).tv (S.ideal b n x y)
def change (b : Bool) (a : Board) (p : Rates) :=
  (S.L.edit b a p).tv (tuple b a p)
def editCost (b : Bool) :=
  (S.tip b).E fun v => (Network.iid v.board.ports (S.pool (!b))).E (S.change b v.board)

theorem ideal_E (b : Bool) (n : ℕ) (x y : Hist) (f : State × Point → ℝ) :
    (S.ideal b n x y).E f =
    (S.insideAt b n x).E fun u => (S.latent (!b) n y).E fun z =>
      (exposure b u z).E f :=
  Law.E_comm _ _ fun z u => (exposure b u z).E f

theorem crossing_error (b : Bool) (n : ℕ) :
    (S.history b n).E (fun x => (S.history (!b) n).E (S.mismatch b n x)) ≤ S.editCost b := by
  let f (x y : Hist) := ((S.build n).line b x y).chooseTest (S.ideal b n x y)
  have he : S.editCost b =
      (S.history b n).E (fun x => (S.history (!b) n).E fun y =>
        (S.insideAt b n x).E fun u => (S.latent (!b) n y).E fun z =>
          S.change b u.v.board (update u.p u.v.root z)) := by
    refine Eq.trans ?_ (S.pointed_E b n (fun v _ p => S.change b v.board p))
    apply Law.E_congr
    intro v
    exact congrArg (fun P => Law.E P (S.change b v.board)) (S.sample_pool _ n _).symm
  change (S.history b n).E (fun x => (S.history (!b) n).E fun y =>
    ((S.build n).line b x y).E (f x y) - (S.ideal b n x y).E (f x y)) ≤ _
  simp only [Law.E_sub]
  rw [S.line_E b n f,he]
  simp only [S.ideal_E,← Law.E_sub]
  apply Law.E_mono; intro x
  apply Law.E_mono; intro y
  apply Law.E_mono_pos; intro u hu
  apply Law.E_mono; intro z
  rw [exposure_eq (S.inside_ready hu)]
  unfold change crossing
  exact Law.test_le (S.L.edit b u.v.board (update u.p u.v.root z))
    (tuple b u.v.board (update u.p u.v.root z)) (fun c => f x y (copyAt u.v u.t c)) (fun _ => Law.test_range _ _ _)

def totalBill (b : Bool) :=
  (S.tip b).E fun v => (Network.iid v.board.ports (S.pool (!b))).E (S.L.bill b v)

theorem edit_bound {B : ℝ} (hb : S.Children B) (b : Bool) {t : ℝ} (ht : 0 < t) :
    S.editCost b ≤ (1+t)*S.totalBill b + B / t := by
  let h (v : Focus) := (Network.iid v.board.ports (S.pool (!b))).E (S.L.bill b v)
  have he : S.editCost b ≤ (S.tip b).E (fun v => h v + ∑ j ∈ v.rest, h (v.turn j)) := by
    apply Law.E_mono_pos
    intro v hv
    have hu := Ready.of_tip hv
    refine le_trans (Law.E_mono _ (g := fun p => ∑ i ∈ v.board.ports, S.L.bill b ⟨v.board,i⟩ p)
      (fun p => (Law.tv_comm _ _).le.trans (S.L.edit_error hu.good p))) ?_
    rw [Law.E_sum,← add_sum_erase _ _ hu.fits]
    exact le_rfl
  rw [Law.E_add,S.reverse b (fun v i => h (v.turn i))] at he
  refine he.trans ?_
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right (hb.2 b) ht.le))
  rw [totalBill,← Law.E_div,← Law.E_scale,← Law.E_add,← Law.E_add]
  apply Law.E_mono_pos
  intro v _
  have hv : Valid (h v) := ok_mean _ (fun _ => Law.tv_range _ _)
  let c := (v.rest.card:ℝ)
  change h v + (∑ _ ∈ v.rest, h v) ≤ (1+t)*h v+c^2/t
  rw [sum_const,nsmul_eq_mul]
  change h v + c*h v ≤ _
  rcases le_total c t with he|he
  · linarith only [mul_le_mul_of_nonneg_right he hv.1,div_nonneg (sq_nonneg c) ht.le]
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : c ≤ c^2/t := (le_div_iff₀ ht).mpr (by nlinarith)
  linarith only [mul_le_of_le_one_right hc hv.2,mul_nonneg ht.le hv.1,ha]

end Scheme
end ThreeSat.Survey
