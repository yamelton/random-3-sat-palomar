module
public import ThreeSat.Survey.Wave
import all ThreeSat.Survey.Wave
public import ThreeSat.Survey.Variance
import all ThreeSat.Survey.Variance
@[expose] public section


/-! Conditional variance of the latent number after seeing the public history. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path Function
namespace Scheme
variable (S : Scheme)

theorem row_drop {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (b : Bool) (n : ℕ)
    (f : Rates → Rate → ℝ) :
    (Network.iid s (S.history b n)).E (fun t =>
      (S.row b n (s.erase i) t).E (fun p => (S.latent b n (t i)).E (f p))) =
    (Network.iid (s.erase i) (S.pool b)).E fun p => (S.pool b).E (f p) := by
  rw [← S.sample_pool b n,Law.E_bind,← S.latent_pool b n]
  rw [Network.iid,Law.E_isolate _ hi]
  apply Law.E_congr
  intro t
  rw [Law.E_comm (S.row b n (s.erase i) t)]
  apply Law.E_congr
  intro x
  have he : S.row b n (s.erase i) (update t i x) = S.row b n (s.erase i) t :=
    Law.batch_congr fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [he,update_self,Law.E_comm]

theorem row_erase {s : Finset ℕ} {i : ℕ} (b : Bool) (n : ℕ) (u : Row Hist) (x : Hist) :
    S.row b n (s.erase i) (update u i x) = S.row b n (s.erase i) u :=
  Law.batch_congr fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem wave_variance (b : Bool) (n : ℕ) (f : Rate → ℝ) {D : Test}
    (h : ∀ s : Couple, (f s.1 - f s.2)^2 ≤ D s) :
    (S.history b n).E (fun t => variance (S.latent b n t) f) ≤ S.wave 1 b n D := by
  induction n generalizing b D f with
  | zero =>
    simp only [Frame.history,Law.E_pure,variance,latent,wave]
    exact Law.E_mono _ fun x => Law.E_mono _ fun y => h (x,y)
  | succ n ih =>
    rw [wave,one_mul,S.wave_history _ _ _ n,extra,Frame.history,Law.E_bind,← Law.E_add]
    refine Law.E_mono _ fun v => ?_
    let F (p : Rates) := (S.scatter b v p).E f
    have hu (t : Row Hist) :
        variance (S.latent b (n+1) (.node v t)) f =
        (S.row (!b) n v.rest t).E (fun p => variance (S.scatter b v p) f) +
          variance (S.row (!b) n v.rest t) F := variance_bind _ _ _
    simp only [Law.E_map,hu,Law.E_add]
    refine add_le_add ?_ ?_
    · rw [← S.sample_pool (!b) n,Law.E_bind]
      exact Law.E_mono _ fun _ => Law.E_mono _ fun _ => Law.E_mono _ fun x =>
        Law.E_mono _ fun y => h (x,y)
    · refine le_trans (Law.E_mono _ fun t => variance_batch v.rest
        (fun i => S.latent (!b) n (t i)) F) ?_
      rw [Law.E_sum]
      apply sum_le_sum
      intro i hi
      let g (t : Row Hist) := (S.row (!b) n (v.rest.erase i) t).E fun p =>
        variance (S.latent (!b) n (t i)) (fun x => F (update p i x))
      change (Network.iid _ _).E g ≤ _
      rw [Network.iid,Law.E_isolate _ hi]
      apply Law.E_mono
      intro u
      simp only [g,S.row_erase,update_self]
      rw [Law.E_comm]
      apply Law.E_mono
      intro p
      refine ih (!b) (fun x => F (update p i x)) ?_
      intro s
      let K := S.insertAt b v i p
      change ((K s.1).E f - (K s.2).E f)^2 ≤ _
      have he : (K s.1).E f - (K s.2).E f =
          ((K s.1).prod (K s.2)).E (fun z => f z.1 - f z.2) := by simp
      rw [he]
      exact (Law.E_sq _ _).trans (Law.E_mono _ (fun z => h z))

def estimate (b : Bool) (n : ℕ) (t : Hist) : Rate :=
  let Q := S.latent b n t
  ⟨Q.E Subtype.val,Q.E_nonneg fun x => x.2.1,by
    have hn : Q.support.Nonempty := by
      by_contra he
      simpa [not_nonempty_iff_eq_empty.mp he] using Q.total
    rw [Q.E_eq]
    exact (sum_lt_sum_of_nonempty hn (fun i hi =>
      mul_lt_of_lt_one_right ((Q.mem _).mp hi) i.2.2)).trans_eq Q.total⟩

def guess (b : Bool) (n : ℕ) (t : Row Hist) : Rates := fun i => S.estimate b n (t i)
def deviation (b : Bool) (n : ℕ) :=
  (S.history b n).E fun t => (S.latent b n t).E fun x =>
    |x.val-(S.estimate b n t).val|

theorem deviation_wave (b : Bool) (n : ℕ) :
    S.deviation b n ^ 2 ≤ S.wave 1 b n diff := by
  let f (x : Rate) := x.val
  refine le_trans ?_ (S.wave_variance b n f (D := diff) fun _ => le_rfl)
  exact (Law.E_sq _ _).trans (Law.E_mono _ fun t => variance_estimate (S.latent b n t) f)

end Scheme
end ThreeSat.Survey
