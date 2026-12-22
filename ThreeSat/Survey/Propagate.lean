module
public import ThreeSat.Survey.Renew
import all ThreeSat.Survey.Renew
public import ThreeSat.Survey.Estimate
import all ThreeSat.Survey.Estimate
@[expose] public section


/-! Exterior sensitivity without an explicit coupling of latent
histories. At a shared socket integrate out the common variables
before applying Hellinger convexity. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path Function

variable {Ω Γ : Type}

theorem hellinger_iid (P Q : Law Γ) (K : Γ → Law Ω) :
    (P.bind K).hellinger (Q.bind K) ≤ P.E (fun x => Q.E fun y => (K x).hellinger (K y)) := by
  have he (A : Law Γ) (B : Law Ω) : A.bind (fun _ => B) = B := Law.ext fun _ => A.E_const _
  have hh := P.hellinger_kernel K (fun _ => Q.bind K)
  rw [he] at hh
  refine hh.trans (P.E_mono fun x => ?_)
  have hu := Q.hellinger_kernel (fun _ => K x) K
  rwa [he] at hu

def compare (H : Hist → Law Ω) (x y : Hist) := (H x).hellinger (H y)
namespace Scheme
variable (S : Scheme)

def signal (b : Bool) (n : ℕ) (K : Rate → Law Ω) (x : Hist) :=
  (S.latent b n x).bind K

def relay (b : Bool) (v : Focus) (i : ℕ) (p : Rates) (K : Rate → Law Ω) (x : Rate) :=
  (S.insertAt b v i p x).bind K

theorem signal_step {v : Focus} {i : ℕ} (hi : i ∈ v.rest) (b : Bool) (n : ℕ)
    (K : Rate → Law Ω) (u : Row Hist) (x : Hist) :
    S.signal b (n+1) K (.node v (update u i x)) =
      (S.row (!b) n (v.rest.erase i) u).bind fun p =>
        S.signal (!b) n (S.relay b v i p K) x := by
  apply Law.ext
  intro f
  simp only [signal,latent,Law.E_bind]
  rw [Law.E_isolate _ hi]
  have he := S.row_erase (s := v.rest) (i := i) (!b) n u x
  unfold row at he
  rw [he,update_self]; rfl

theorem wave_hel (b : Bool) {n d : ℕ} (hd : d ≤ n) (K : Rate → Law Ω) {D : Test}
    (h : ∀ s : Couple, (K s.1).hellinger (K s.2) ≤ D s) :
    swapCost S.toFrame b n d (compare (S.signal b n K)) ≤ S.wave 0 b d D := by
  induction d generalizing b n D K with
  | zero =>
    simp only [swapCost,Frame.renew,wave]
    rw [← S.latent_pool b n,Law.E_bind]
    refine Law.E_mono _ fun x => ?_
    simp only [Law.E_bind]
    rw [Law.E_comm (S.latent b n x)]
    exact Law.E_mono _ fun y => (hellinger_iid _ _ _).trans
      (Law.E_mono _ fun i => Law.E_mono _ fun j => h (i,j))
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [wave,zero_mul,zero_add,S.wave_history _ _ _ n,swapCost_succ]
      refine Law.E_mono _ fun v => sum_le_sum fun i hi => Law.E_mono _ fun u => ?_
      let P := S.row (!b) n (v.rest.erase i) u
      let g (p : Rates) := compare (S.signal (!b) n (S.relay b v i p K))
      refine le_trans (b := swapCost S.toFrame (!b) n d (fun x y => P.E fun p => g p x y)) ?_ ?_
      · apply swapCost_mono
        intro x y
        unfold replaceAt compare
        rw [S.signal_step hi,S.signal_step hi]
        exact Law.hellinger_kernel _ _ _
      · rw [swapCost_E]
        refine Law.E_mono _ fun p => ih (!b) (Nat.le_of_succ_le_succ hd) (S.relay b v i p K) ?_
        intro s
        unfold relay duplicate
        exact (hellinger_iid _ _ _).trans
          (Law.E_mono _ fun x => Law.E_mono _ fun y => h (x,y))

theorem guide_hel (b : Bool) (n : ℕ) (x : Hist) (s : Couple) :
    (S.guide b n x s.1).hellinger (S.guide b n x s.2) ≤ 3 * clip s := by
  refine (Law.hellinger_kernel _ _ _).trans (Law.E_le _ fun u _ => ?_)
  rw [exposure,exposure,Law.hellinger_equal]
  exact hel_edge _ _ _ _

theorem ideal_hel (b : Bool) {n d : ℕ} (hd : d ≤ n) (x : Hist) :
    swapCost S.toFrame (!b) n d (compare (S.ideal b n x)) ≤ 3 * S.wave 0 (!b) d clip :=
  (S.wave_hel (!b) hd (S.guide b n x) (D := fun s => 3*clip s)
    (S.guide_hel b n x)).trans_eq (S.wave_scale _ _ _ _ _)

end Scheme
end ThreeSat.Survey
