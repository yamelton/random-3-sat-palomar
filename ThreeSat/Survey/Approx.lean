module
public import ThreeSat.Survey.EdgeCost
import all ThreeSat.Survey.EdgeCost
@[expose] public section


/-! The estimated rule uses only the public histories of the children.
The extension at the root is drawn independently of its state. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path Function
namespace Scheme
variable (S : Scheme)

def fill (b : Bool) (n : ℕ) (u : Inside) : Inside :=
  ⟨u.v,u.t,S.guess (!b) n u.t⟩

def estimated (n : ℕ) : Interior := fun b x =>
  (S.insideAt b n x).map (S.fill b n)

def H (n : ℕ) := advice (S.estimated n)

theorem twins_H (n : ℕ) : Twins (S.H n) act := by
  apply twins
  intro b x u hu
  obtain ⟨v,hv,rfl⟩ := (Law.atom_map_pos _ _ _).mp hu
  exact S.inside_ready (u := v) hv

def fitted (b : Bool) (n : ℕ) (a : Star) :=
  tuple b a.1 (S.guess (!b) n a.2)

def fState (b : Bool) (n : ℕ) (x y : Hist) :=
  edge b (S.estimate b n x) (S.estimate (!b) n y)

def spread (b : Bool) (n : ℕ) :=
  (S.history b n).E fun x => (S.estimated n b x).E fun u =>
    |(number b u).val - (S.estimate b n x).val|

def surprise (b : Bool) (n : ℕ) (a : Board) :=
  (S.sample (!b) n a.ports).E fun z =>
    (tuple b a z.2).tv (S.fitted b n (a,z.1))

def starErr (b : Bool) (n : ℕ) :=
  (S.classes b n).E fun a => (S.paint b n a).tv (S.fitted b n a)
def linkErr (n : ℕ) :=
  (S.pairs n).E fun k => (S.link n k).tv (S.fState true n k.1 k.2)

theorem surprise_bound {b : Bool} (n : ℕ) {a : Board} (ha : Good b a)
    {t : ℝ} (ht : 0 < t) :
    S.surprise b n a ≤ t*(2*(a.n*S.deviation (!b) n)) + S.cap (!b)^a.n/t := by
  have he := (S.sample (!b) n a.ports).E_mono fun z =>
    tuple_error ha z.2 (S.guess (!b) n z.1) ht
  rw [Law.E_add,Law.E_scale,Law.E_scale,S.row_discrepancy,Law.E_div,S.row_inverse,
    Board.ports,card_range] at he
  exact he

theorem estimate_regular (b : Bool) (n : ℕ) :
    (S.arrival b n).E (fun u =>
      |(number b u).val-(S.estimate b n (see n u)).val|) ≤ S.drift b + S.deviation b n := by
  let f (x : Hist) (p : Rate) := |p.val-(S.estimate b n x).val|
  have he : S.deviation b n =
      (S.arrival b n).E fun u => (S.L.kernel b (number b u)).E (f (see n u)) := by
    exact (S.shifted b n f).symm
  have hh : S.drift b = (S.arrival b n).E (fun u => S.shift b (number b u)) := by
    apply Law.E_congr
    intro v
    exact congrArg (fun P => Law.E P (fun p => S.shift b (send b v p))) (S.sample_pool _ n _).symm
  rw [he,hh,← Law.E_add]
  apply Law.E_mono; intro u
  rw [shift,← Law.E_add]
  exact Law.E_ge _ fun _ _ => abs_sub_le _ _ _

theorem spread_bound (b : Bool) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    S.spread b n ≤
      t*(3*((S.tip b).E (fun v => (v.rest.card:ℝ))*S.deviation (!b) n)) +
      (S.tip b).E (fun v => S.cap (!b)^v.rest.card)/t + (S.drift b + S.deviation b n) := by
  simp only [spread,estimated,Law.E_map]
  rw [S.inside_E]
  let g (u : Inside) := |(number b (S.fill b n u)).val - (number b u).val|
  refine le_trans (b := (S.arrival b n).E g + (S.arrival b n).E (fun u =>
      |(number b u).val-(S.estimate b n (see n u)).val|))
    (by rw [← Law.E_add]; exact Law.E_mono _ fun _ => abs_sub_le _ _ _) ?_
  refine add_le_add ?_ (S.estimate_regular b n)
  rw [arrival,Law.E_bind,← Law.E_mul,← Law.E_scale,← Law.E_scale,← Law.E_div,← Law.E_add]
  apply Law.E_mono_pos
  intro v hv
  have he := (S.sample (!b) n v.rest).E_mono fun z =>
    send_error (Ready.of_tip hv) z.2 (S.guess (!b) n z.1) ht
  rw [Law.E_add,Law.E_scale,Law.E_scale,S.row_discrepancy,Law.E_div,S.row_inverse] at he
  refine le_trans ?_ he
  exact Law.E_mono _ fun _ => (abs_sub_comm _ _).le

theorem mixture (K Q : Law Rate) (a c : Rate) :
    (K.bind fun s => Q.bind (edge true s)).tv (edge true a c) ≤
      K.E (fun s => |s.val-a.val|)*Q.E invGap +
      Q.E (fun s => |s.val-c.val|)*invGap a := by
  let R := edge true a c
  have h := (K.prod Q).tv_kernel (fun z => edge true z.1 z.2) (fun _ => R)
  have he : (K.prod Q).bind (fun _ => R) = R := Law.ext fun g => (K.prod Q).E_const (R.E g)
  rw [he] at h
  refine h.trans ((Law.E_mono (K.prod Q) fun z => edge_both true z.1 a z.2 c).trans_eq ?_)
  rw [Law.E_prod]
  simp only [Law.E_add,Law.E_mul,Law.E_scale,Law.E_const]

theorem link_bound (n : ℕ) :
    S.linkErr n ≤ S.deviation true n * S.cap false + S.deviation false n * S.cap true := by
  refine le_trans (b := S.deviation true n * S.cap false +
      S.deviation false n * (S.history true n).E (fun x => invGap (S.estimate true n x))) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (S.estimate_cap true n) (S.dev_nn _ _)))
  rw [linkErr,Frame.pairs,Law.E_prod,deviation,deviation,cap,← S.latent_pool false n,
    Law.E_bind,← Law.E_mul,← Law.E_scale,← Law.E_add]
  apply Law.E_mono; intro x
  rw [← Law.E_scale (S.history false n),← Law.E_mul (S.history false n),← Law.E_add]
  apply Law.E_mono; intro y
  unfold link fState
  exact mixture _ _ _ _

end Scheme
end ThreeSat.Survey
