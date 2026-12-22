module
public import ThreeSat.Survey.Arrival
import all ThreeSat.Survey.Arrival
@[expose] public section


/-! Exact balance of the two ends of a uniformly pointed socket. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open Function
namespace Scheme
variable (S : Scheme)

def paint (b : Bool) (n : ℕ) (a : Star) :=
  (S.row (!b) n a.1.ports a.2).bind (S.L.edit b a.1)
def link (n : ℕ) (k : Key) :=
  (S.latent true n k.1).bind fun t => (S.latent false n k.2).bind (edge true t)

theorem link_E (b : Bool) (n : ℕ) (x y : Hist) (f : State → ℝ) :
    (S.link n (orient b x y)).E f =
    (S.latent b n x).E fun t => (S.latent (!b) n y).E fun p => (edge b t p).E f := by
  cases b
  · rw [Law.E_comm]
    simp only [link,orient,Bool.false_eq_true,if_false,Bool.not_false,Law.E_bind]
    exact Law.E_congr _ fun t => Law.E_congr _ fun p => by rw [← edge_flip true]; rfl
  · rfl

theorem attach (b : Bool) (n : ℕ) (f : Tag → ℝ) :
    (S.tip b).E (fun v => (S.sample (!b) n v.board.ports).E fun z =>
      (S.L.edit b v.board z.2).E (fun c =>
        f (orient b (branch n v z.1) (z.1 v.root),c v.root))) =
      ((S.pairs n).joint (S.link n)).E f := by
  rw [S.pointed_E b n (fun v t p =>
    (S.L.edit b v.board p).E fun c => f (orient b (branch n v t) (t v.root),c v.root)),
    ← S.view b n,Law.E_joint,Law.E_bind]
  apply Law.E_congr_pos
  intro x hx
  rw [Law.E_map]
  apply Law.E_congr
  intro y
  rw [S.link_E b n x y (fun s => f (orient b x y,s)),← S.inside_latent hx,Law.E_bind]
  refine Law.E_congr_pos _ fun u hu => ?_
  rw [Law.E_comm (S.L.kernel b (number b u))]
  apply Law.E_congr
  intro t
  have he := S.L.edit_at (S.inside_ready hu) (update u.p u.v.root t)
  rw [skip_branch,update_self,show branch n u.v u.t = x from S.inside_see hx hu]
  rw [Lift.target,send_update,update_self] at he
  exact congrArg (fun P => Law.E P (fun s => f (orient b x y,s))) he

theorem balance (n : ℕ) (b : Bool) (f : Tag → ℝ) :
    ((S.classes b n).joint (S.paint b n)).E
        (fun x => ∑ i ∈ x.1.1.ports, f (tag n b x i)) =
    intensity S.beta b * ((S.pairs n).joint (S.link n)).E f := by
  rw [Law.E_joint]
  simp only [Law.E_sum]
  refine (S.spoke b n (fun v t => (S.paint b n (v.board,t)).E fun c =>
    f (tag n b ((v.board,t),c) v.root))).trans ?_
  exact congrArg (intensity S.beta b * ·) (S.attach b n f)

def build (n : ℕ) : Plant where
  toFrame := S.toFrame
  depth := n
  colour b := S.paint b n
  state := S.link n
  balance := S.balance n

theorem responsible (n : ℕ) : Responsible (S.build n) act where
  var x _ _ hi := act_safe hi x.1.2
  cl x hx := by
    obtain ⟨ha,hc⟩ := (Law.joint_pos _ _ _).mp hx
    obtain ⟨p,_,hp⟩ := (Law.atom_bind_pos _ _ _).mp hc
    exact S.L.edit_safe (fun _ => S.three _ (S.class_pos ha).1) p hp

def crossing (b : Bool) (u : Inside) (z : Rate) :=
  (S.L.edit b u.v.board (update u.p u.v.root z)).map fun c =>
    (c u.v.root,pointed u.v u.t c)

theorem line_E (b : Bool) (n : ℕ) (f : Hist → Hist → State × Point → ℝ) :
    (S.history b n).E (fun x => (S.history (!b) n).E fun y =>
      ((S.build n).line b x y).E (f x y)) =
    (S.history b n).E fun x => (S.history (!b) n).E fun y =>
      (S.insideAt b n x).E fun u => (S.latent (!b) n y).E fun z =>
        (S.crossing b u z).E (f x y) := by
  refine ((S.build n).line_E b f).trans ?_
  let g (v : Focus) (t : Row Hist) (p : Rates) := (S.L.edit b v.board p).E fun c =>
    f (branch n v t) (t v.root) (c v.root, mask (pointed v t c))
  refine Eq.trans (b := (S.tip b).E fun v =>
    (S.sample (!b) n v.board.ports).E fun z => g v z.1 z.2) ?_ ?_
  · simp only [Plant.root,center,tag,key,inside]
    rfl
  rw [S.pointed_E b n g]
  apply Law.E_congr_pos
  intro x hx
  apply Law.E_congr
  intro y
  refine Law.E_congr_pos _ fun u hu => Law.E_congr _ fun z => ?_
  have hp := (S.arrival_pos (S.inside_pos hu)).2.1
  have ht := hp u.v.root (notMem_erase _ _)
  simp only [g,skip_branch,update_self,show branch n u.v u.t = x from S.inside_see hx hu,
    crossing,Law.E_map,mask,restore,pointed,update_idem]
  rw [← ht,update_eq_self]

end Scheme
end ThreeSat.Survey
