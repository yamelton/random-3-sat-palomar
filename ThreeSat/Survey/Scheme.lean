module
public import ThreeSat.Survey.Edit
import all ThreeSat.Survey.Edit
@[expose] public section


/-! A stationary, finite recursion. A cut records the public history
and leaves a distribution on its latent number. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

structure Scheme extends Frame where
  L : Lift
  pool : Bool → Law Rate
  fixed : ∀ b, (tip b).bind (fun v => (Network.iid v.rest (pool (!b))).bind fun p =>
    L.kernel b (send b v p)) = pool b

namespace Scheme
variable (S : Scheme)

def latent : Bool → ℕ → Hist → Law Rate
  | b, 0, _ => S.pool b
  | b, _+1, .empty => S.pool b
  | b, n+1, .node v t =>
    (Law.batch v.rest (fun i => latent (!b) n (t i))).bind
      fun p => S.L.kernel b (send b v p)

def row (b : Bool) (n : ℕ) (s : Finset ℕ) (t : Row Hist) :=
  Law.batch s (fun i => S.latent b n (t i))
def joint (b : Bool) (n : ℕ) :=
  (S.history b n).joint (S.latent b n)
def sample (b : Bool) (n : ℕ) (s : Finset ℕ) :=
  (Network.iid s (S.history b n)).joint (S.row b n s)

theorem sample_eq (b : Bool) (n : ℕ) (s : Finset ℕ) :
    S.sample b n s = (Network.iid s (S.joint b n)).map
      (fun z => (fun i => (z i).1,fun i => (z i).2)) :=
  Law.batch_joint s _ (fun _ => S.latent b n)

theorem sample_proj {b : Bool} {n : ℕ}
    (h : (S.joint b (n+1)).map (fun z => (z.1.cut n,z.2)) = S.joint b n)
    (s : Finset ℕ) (f : Row Hist → Rates → ℝ) :
    (S.sample b (n+1) s).E (fun z => f (fun i => (z.1 i).cut n) z.2) =
    (S.sample b n s).E (fun z => f z.1 z.2) := by
  rw [S.sample_eq,S.sample_eq]
  have he := Law.batch_map s (fun _ => S.joint b (n+1))
    (fun _ z => (z.1.cut n,z.2))
  simp only [h] at he
  unfold Network.iid
  rw [← he]
  simp only [Law.E_map]
  apply Law.E_congr_pos
  intro x hx
  · have hu : Law.Padded s (fun i => ((x i).1.cut n,(x i).2)) := fun i hi => by
      dsimp only
      rw [Law.padded hx i hi]
      change (Hist.cut n default, (default : Rate)) = _
      rw [Hist.cut_default]; rfl
    simp only [hu.trim_eq]

theorem joint_E (b : Bool) (n : ℕ) (f : Hist → Rate → ℝ) :
    (S.joint b (n+1)).E (fun z => f z.1 z.2) =
    (S.tip b).E fun v => (S.sample (!b) n v.rest).E fun z =>
      (S.L.kernel b (send b v z.2)).E (f (.node v z.1)) := by
  simp only [joint,Frame.history,sample,Law.E_joint,Law.E_bind,Law.E_map,latent,row]

theorem joint_cut (b : Bool) (n : ℕ) :
    (S.joint b (n+1)).map (fun z => (z.1.cut n,z.2)) = S.joint b n := by
  induction n generalizing b with
  | zero =>
    apply Law.ext
    intro f
    change (S.joint b 1).E (fun z => f (z.1.cut 0,z.2)) = (S.pool b).E (fun t => f (.empty,t))
    rw [S.joint_E b 0 (fun x t => f (x.cut 0,t)),← S.fixed b]
    simp only [Hist.cut_zero,sample,Law.E_joint,row,latent,Law.E_const,Law.E_bind,Network.iid]
  | succ n ih =>
    apply Law.ext
    intro f
    rw [Law.E_map,S.joint_E b (n+1) (fun x t => f (x.cut (n+1),t)),
      S.joint_E b n (fun x t => f (x,t))]
    exact Law.E_congr _ fun v => S.sample_proj (ih (!b)) v.rest
      (fun u p => (S.L.kernel b (send b v p)).E (fun t => f (.node v u,t)))

theorem shifted (b : Bool) (n : ℕ) (f : Hist → Rate → ℝ) :
    (S.tip b).E (fun v => (S.sample (!b) n v.rest).E fun z =>
      (S.L.kernel b (send b v z.2)).E (f (branch n v z.1))) =
    (S.history b n).E (fun x => (S.latent b n x).E (f x)) := by
  change _ = (S.joint b n).E (fun z => f z.1 z.2)
  rw [← S.joint_cut b n,Law.E_map,S.joint_E b n (fun x t => f (x.cut n) t)]
  apply Law.E_congr
  intro v
  refine Law.E_congr_pos _ fun z hz => ?_
  have h := (Law.joint_pos _ _ _).mp hz
  rw [branch,(Law.padded h.1).trim_eq]

theorem latent_pool (b : Bool) (n : ℕ) :
    (S.history b n).bind (S.latent b n) = S.pool b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Law.ext
    intro f
    rw [← ih]
    change (S.joint b (n+1)).E (fun z => f z.2) = (S.joint b n).E (fun z => f z.2)
    rw [← S.joint_cut b n]; rfl

theorem sample_pool (b : Bool) (n : ℕ) (s : Finset ℕ) :
    (Network.iid s (S.history b n)).bind (S.row b n s) = Network.iid s (S.pool b) := by
  rw [← S.latent_pool b n]
  exact Law.batch_bind _ _ fun _ => _

theorem latent_in {b : Bool} {n : ℕ} {x : Hist} {p : Rate}
    (h : 0 < (S.history b n).atom x) (h' : 0 < (S.latent b n x).atom p) :
    0 < (S.pool b).atom p := by
  rw [← S.latent_pool b n]
  exact (Law.atom_bind_pos _ _ _).mpr ⟨x,h,h'⟩

end Scheme
end ThreeSat.Survey
