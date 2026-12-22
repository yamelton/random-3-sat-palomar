module
public import ThreeSat.Survey.Scheme
import all ThreeSat.Survey.Scheme
@[expose] public section


/-! Disintegrate a pointed law by the visible half-tree. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open Function

def see (n : ℕ) (u : Inside) := branch n u.v u.t
def number (b : Bool) (u : Inside) := send b u.v u.p

namespace Scheme
variable (S : Scheme)

theorem sample_take (b : Bool) (n : ℕ) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s)
    (f : Row Hist → Rates → ℝ) :
    (S.sample b n s).E (fun z => f z.1 z.2) =
    (S.sample b n (s.erase i)).E fun z => (S.joint b n).E fun y =>
      f (update z.1 i y.1) (update z.2 i y.2) := by
  rw [S.sample_eq,S.sample_eq,Law.E_map,Law.E_map,Network.iid,Law.E_isolate _ hi]
  apply Law.E_congr
  intro u
  apply Law.E_congr
  intro x
  congr 1 <;> funext j <;> by_cases he : j = i
  all_goals first | subst j; simp | simp [update_of_ne he]

def arrival (b : Bool) (n : ℕ) :=
  (S.tip b).bind fun v =>
    (S.sample (!b) n v.rest).map fun z => (⟨v,z.1,z.2⟩ : Inside)

def insideAt (b : Bool) (n : ℕ) := (S.arrival b n).fiber (see n)

theorem arrival_pos {b : Bool} {n : ℕ} {u : Inside} (h : 0 < (S.arrival b n).atom u) :
    Ready b u.v ∧ Law.Padded u.v.rest u.t ∧ Law.Padded u.v.rest u.p := by
  obtain ⟨v,hv,hh⟩ := (Law.atom_bind_pos _ _ _).mp h
  obtain ⟨z,hz,rfl⟩ := (Law.atom_map_pos _ _ _).mp hh
  have he := (Law.joint_pos _ _ _).mp hz
  exact ⟨Ready.of_tip hv,Law.padded he.1,Law.padded he.2⟩

theorem arrival_law (b : Bool) (n : ℕ) : (S.arrival b n).map (see n) = S.history b n := by
  rw [← S.branch_law b n]
  apply Law.ext
  intro f
  simp only [arrival,sample,see,Law.E_joint,Law.E_map,Law.E_bind,Law.E_const]

theorem inside_E (b : Bool) (n : ℕ) (f : Hist → Inside → ℝ) :
    (S.history b n).E (fun x => (S.insideAt b n x).E (f x)) =
    (S.arrival b n).E (fun u => f (see n u) u) := by
  rw [← S.arrival_law b n]
  exact Law.cond_E _ _ _

theorem inside_pos {b : Bool} {n : ℕ} {x : Hist} {u : Inside}
    (hu : 0 < (S.insideAt b n x).atom u) : 0 < (S.arrival b n).atom u := by
  unfold insideAt Law.fiber Law.given at hu
  split at hu
  · rename_i h
    have hh := (Law.fiber_pos (S.arrival b n) (see n) (y := x) h u).mp
    exact (hh (by unfold Law.fiber Law.given; rwa [dif_pos h])).1
  · exact hu

theorem inside_ready {b : Bool} {n : ℕ} {x : Hist} {u : Inside}
    (hu : 0 < (S.insideAt b n x).atom u) : Ready b u.v :=
  (S.arrival_pos (S.inside_pos hu)).1

theorem inside_number (b : Bool) (n : ℕ) (f : Hist → Rate → ℝ) :
    (S.history b n).E (fun x => (S.insideAt b n x).E (fun u =>
      (S.L.kernel b (number b u)).E (f x))) =
    (S.history b n).E (fun x => (S.latent b n x).E (f x)) := by
  rw [S.inside_E]
  exact S.shifted b n f

theorem inside_see {b : Bool} {n : ℕ} {x : Hist} {u : Inside}
    (hx : 0 < (S.history b n).atom x) (hu : 0 < (S.insideAt b n x).atom u) :
    see n u = x := by
  rw [← S.arrival_law b n] at hx
  exact ((Law.fiber_pos _ _ hx _).mp hu).2

theorem inside_latent {b : Bool} {n : ℕ} {x : Hist} (hx : 0 < (S.history b n).atom x) :
    (S.insideAt b n x).bind (fun u => S.L.kernel b (number b u)) = S.latent b n x := by
  apply Law.ext
  intro f
  apply mul_left_cancel₀ hx.ne'
  rw [← Law.indicator _ _ (fun y =>
    ((S.insideAt b n y).bind (fun u => S.L.kernel b (number b u))).E f),
    ← Law.indicator _ _ (fun y => (S.latent b n y).E f)]
  simpa only [Law.E_bind,Law.E_scale] using S.inside_number b n (fun y t => ind (y = x)*f t)

theorem pointed_E (b : Bool) (n : ℕ) (f : Focus → Row Hist → Rates → ℝ) :
    (S.tip b).E (fun v => (S.sample (!b) n v.board.ports).E fun z => f v z.1 z.2) =
    (S.history b n).E fun x => (S.history (!b) n).E fun y =>
      (S.insideAt b n x).E fun u => (S.latent (!b) n y).E fun t =>
        f u.v (update u.t u.v.root y) (update u.p u.v.root t) := by
  have he := S.inside_E b n (fun _ u => (S.joint (!b) n).E fun z =>
    f u.v (update u.t u.v.root z.1) (update u.p u.v.root z.2))
  refine Eq.trans ?_ (he.symm.trans ?_)
  · simp only [arrival,Law.E_bind,Law.E_map]
    exact Law.E_congr_pos _ fun v hv => S.sample_take _ _ (S.tip_pos hv).2 (f v)
  · apply Law.E_congr
    intro x
    exact Law.E_comm (S.insideAt b n x) (S.history (!b) n) fun u y => (S.latent (!b) n y).E fun t =>
      f u.v (update u.t u.v.root y) (update u.p u.v.root t)

end Scheme
end ThreeSat.Survey
