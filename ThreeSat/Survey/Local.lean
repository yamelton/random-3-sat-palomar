module
public import ThreeSat.Survey.Approx
import all ThreeSat.Survey.Approx
@[expose] public section


/-! Uniform one-step approximation given the interior history. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path Function
namespace Scheme
variable (S : Scheme)

def approximation (b : Bool) (n : ℕ) (x y : Hist) :=
  (S.estimated n b x).bind fun u => exposure b u (S.estimate (!b) n y)

def discrepancyAt (b : Bool) (n : ℕ) (x y : Hist) :=
  (S.ideal b n x y).tv (S.approximation b n x y)

def intended (b : Bool) (n : ℕ) (x y : Hist) :=
  (S.fState b n x y).joint (S.H n b x)

theorem fill_update (b : Bool) (n : ℕ) {v : Focus} (u : Row Hist) (x : Hist) :
    S.guess b n (update u v.root x) = update (S.guess b n u) v.root (S.estimate b n x) := by
  funext j
  by_cases he : j = v.root
  · subst j; rw [guess,update_self,update_self]
  rw [guess,update_of_ne he,update_of_ne he]; rfl

theorem discrepancy_bound (b : Bool) (n : ℕ) :
    (S.history b n).E (fun x => (S.history (!b) n).E (S.discrepancyAt b n x)) ≤
      (S.tip b).E (fun v => S.surprise b n v.board) := by
  let f (x y : Hist) := (S.ideal b n x y).chooseTest (S.approximation b n x y)
  let d (v : Focus) (t : Row Hist) (p : Rates) :=
    (tuple b v.board p).tv (S.fitted b n (v.board,t))
  refine le_trans ?_ (S.pointed_E b n d).symm.le
  apply Law.E_mono; intro x
  apply Law.E_mono; intro y
  change (S.ideal b n x y).E (f x y) - (S.approximation b n x y).E (f x y) ≤ _
  rw [S.ideal_E,approximation,estimated,Law.E_bind,Law.E_map,← Law.E_sub]
  apply Law.E_mono_pos; intro u hu
  rw [← (S.latent (!b) n y).E_const ((exposure _ _ _).E _),← Law.E_sub]
  apply Law.E_mono; intro z
  have hh : Ready b (S.fill b n u).v := S.inside_ready (u := u) hu
  rw [exposure_eq (S.inside_ready hu),exposure_eq hh]
  dsimp only [d,fill,fitted]
  rw [S.fill_update (v := u.v),Law.E_map,Law.E_map]
  exact Law.test_le _ _ _ (fun _ => Law.test_range _ _ _)

theorem approximate (b : Bool) (n : ℕ) (x y : Hist) :
    (S.approximation b n x y).tv (S.intended b n x y) ≤
      (S.estimated n b x).E (fun u =>
        |(number b u).val - (S.estimate b n x).val|) * invGap (S.estimate (!b) n y) := by
  let W := S.fState b n x y
  have he : S.intended b n x y =
      (S.estimated n b x).bind fun u => W.joint (step b u) := by
    apply Law.ext
    intro f
    simp only [intended,H,advice,Law.E_joint,Law.E_bind]
    exact Law.E_comm W (S.estimated n b x) fun s u => (step b u s).E fun z => f (s,z)
  rw [he,← Law.E_mul]
  refine (Law.tv_kernel _ _ _).trans (Law.E_mono _ fun u => ?_)
  rw [exposure,Law.tv_joint_base]
  exact edge_tv _ _ _ _

theorem local_bound (b : Bool) (n : ℕ) :
    (S.build n).localError (S.H n) b ≤
      2 * (S.editCost b + ((S.tip b).E (fun v => S.surprise b n v.board) +
        S.spread b n * S.cap (!b))) := by
  refine ((S.build n).local_le (S.H n) b (S.fState b n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : S.spread b n * (S.history (!b) n).E (fun y => invGap (S.estimate (!b) n y)) ≤
      S.spread b n * S.cap (!b) :=
    mul_le_mul_of_nonneg_left (S.estimate_cap _ _) (Law.E_nonneg _ fun _ =>
      Law.E_nonneg _ fun _ => abs_nonneg _)
  refine le_trans ?_ (add_le_add (S.crossing_error b n) (add_le_add (S.discrepancy_bound b n) he))
  rw [spread,← Law.E_mul,← Law.E_add,← Law.E_add]
  apply Law.E_mono; intro x
  rw [← Law.E_scale,← Law.E_add,← Law.E_add]
  apply Law.E_mono; intro y
  refine (Law.tv_triangle _ (S.ideal b n x y) _).trans (add_le_add le_rfl ?_)
  exact (Law.tv_triangle _ (S.approximation b n x y) _).trans (add_le_add le_rfl
    (S.approximate b n x y))

theorem star_bound (b : Bool) (n : ℕ) :
    S.starErr b n ≤ intensity S.beta b * S.totalBill b +
      (S.vertex b).E (S.surprise b n) := by
  let f (a : Board) (p : Rates) := ∑ i ∈ a.ports, S.L.bill b ⟨a,i⟩ p
  let g (v : Focus) := (Network.iid v.board.ports (S.pool (!b))).E (S.L.bill b v)
  have he : intensity S.beta b * S.totalBill b =
      (S.vertex b).E (fun a => (S.sample (!b) n a.ports).E fun z => f a z.2) := by
    refine (S.palm b g).symm.trans ?_
    apply Law.E_congr; intro a
    refine Eq.trans ?_ (congrArg (fun P => Law.E P (f a)) (S.sample_pool (!b) n a.ports)).symm
    rw [show f a = fun p => ∑ i ∈ a.ports, S.L.bill b ⟨a,i⟩ p from rfl,Law.E_sum]
  rw [he,← Law.E_add,starErr,Frame.classes,Law.E_joint]
  apply Law.E_mono_pos
  intro a ha
  have hg : Good b a := fun e => S.three _ (e ▸ ha)
  rw [surprise,sample,Law.E_joint,Law.E_joint,← Law.E_add]
  apply Law.E_mono
  intro t
  let U := S.row (!b) n a.ports t
  let Q := S.fitted b n (a,t)
  have hh : U.bind (fun _ => Q) = Q := Law.ext fun k => U.E_const (Q.E k)
  have hu := U.tv_kernel (S.L.edit b a) (fun _ => Q)
  rw [hh] at hu
  refine hu.trans ?_
  rw [← Law.E_add]
  exact Law.E_mono _ fun p => (Law.tv_triangle _ (tuple b a p) _).trans
    (add_le_add ((Law.tv_comm _ _).le.trans (S.L.edit_error hg p)) le_rfl)

end Scheme
end ThreeSat.Survey
