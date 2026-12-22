module
public import ThreeSat.Survey.Distance
import all ThreeSat.Survey.Distance
public import ThreeSat.Survey.Line
import all ThreeSat.Survey.Line
@[expose] public section


/-! A common linear recursion bounds two different quantities.
Noise from fresh draws of the correction kernel is needed only
for variance. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path Function
namespace Scheme
variable (S : Scheme)

def scatter (b : Bool) (v : Focus) (p : Rates) := S.L.kernel b (send b v p)
def insertAt (b : Bool) (v : Focus) (i : ℕ) (p : Rates) (t : Rate) :=
  S.scatter b v (update p i t)
def duplicate (K : Rate → Law Rate) (D : Test) (s : Couple) :=
  (K s.1).E fun x => (K s.2).E fun y => D (x,y)

def push (b : Bool) (D : Test) (s : Couple) :=
  (S.tip b).E fun v => ∑ i ∈ v.rest,
    (Network.iid (v.rest.erase i) (S.pool (!b))).E fun p =>
      duplicate (S.insertAt b v i p) D s

def extra (b : Bool) (D : Test) :=
  (S.tip b).E fun v => (Network.iid v.rest (S.pool (!b))).E fun p =>
    (S.scatter b v p).E fun x => (S.scatter b v p).E fun y => D (x,y)

def wave (e : ℝ) : Bool → ℕ → Test → ℝ
  | b, 0, D => (S.pool b).E fun x => (S.pool b).E fun y => D (x,y)
  | b, n+1, D => e*S.extra b D + wave e (!b) n (S.push b D)

theorem wave_add (e : ℝ) (b : Bool) (n : ℕ) (D F : Test) :
    S.wave e b n (fun s => D s + F s) = S.wave e b n D + S.wave e b n F := by
  induction n generalizing b D F with
  | zero => simp [wave]
  | succ n ih =>
    have hp : S.push b (fun s => D s + F s) = fun s => S.push b D s + S.push b F s := by
      funext s; simp [push,duplicate,sum_add_distrib]
    rw [wave,wave,wave,hp,ih]
    simp only [extra,Law.E_add]; ring

theorem wave_scale (e : ℝ) (b : Bool) (n : ℕ) (r : ℝ) (D : Test) :
    S.wave e b n (fun s => r*D s) = r*S.wave e b n D := by
  induction n generalizing b D with
  | zero => simp [wave]
  | succ n ih =>
    have hp : S.push b (fun s => r*D s) = fun s => r*S.push b D s := by
      funext s; simp only [push,duplicate,Law.E_scale,← mul_sum]
    rw [wave,wave,hp,ih]
    simp only [extra,Law.E_scale]; ring

theorem wave_sum (e : ℝ) (b : Bool) (n : ℕ) {ι : Type} (s : Finset ι) (D : ι → Test) :
    S.wave e b n (fun x => ∑ i ∈ s, D i x) = ∑ i ∈ s, S.wave e b n (D i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [zero_mul,sum_empty] using S.wave_scale e b n 0 (fun _ => 1)
  | @insert i s hi ih => simp only [sum_insert hi,S.wave_add,ih]

theorem wave_E (e : ℝ) (b : Bool) (n : ℕ) {ι : Type} (P : Law ι) (D : ι → Test) :
    S.wave e b n (fun x => P.E fun u => D u x) = P.E fun u => S.wave e b n (D u) := by
  simp_rw [P.E_eq,S.wave_sum,S.wave_scale]

theorem wave_mono {e : ℝ} (he : 0 ≤ e) (b : Bool) (n : ℕ) {D F : Test} (h : ∀ s, D s ≤ F s) :
    S.wave e b n D ≤ S.wave e b n F := by
  induction n generalizing b D F with
  | zero => exact Law.E_mono _ fun _ => Law.E_mono _ fun _ => h _
  | succ n ih =>
    rw [wave,wave]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ he) (ih _ ?_)
    · exact Law.E_mono _ fun _ => Law.E_mono _ fun _ => Law.E_mono _ fun _ =>
        Law.E_mono _ fun _ => h _
    · exact fun _ => Law.E_mono _ fun _ => sum_le_sum fun _ _ => Law.E_mono _ fun _ =>
        Law.E_mono _ fun _ => Law.E_mono _ fun _ => h _

theorem wave_nn {e : ℝ} (he : 0 ≤ e) (b : Bool) (n : ℕ) {D : Test} (h : ∀ s, 0 ≤ D s) :
    0 ≤ S.wave e b n D := by
  have hh := S.wave_mono he b n (D := fun _ => 0) h
  have hx := S.wave_scale e b n 0 (fun _ => 1)
  simp only [zero_mul] at hx
  rwa [hx] at hh

theorem wave_push (e : ℝ) (b : Bool) (n : ℕ) (D : Test) :
    S.wave e (!b) n (S.push b D) =
      (S.tip b).E fun v => ∑ i ∈ v.rest, (Network.iid (v.rest.erase i) (S.pool (!b))).E
        fun p => S.wave e (!b) n (duplicate (S.insertAt b v i p) D) := by
  unfold push
  simp_rw [S.wave_E,S.wave_sum,S.wave_E]

theorem wave_history (e : ℝ) (b : Bool) (n k : ℕ) (D : Test) :
    S.wave e (!b) n (S.push b D) =
      (S.tip b).E fun v => ∑ i ∈ v.rest, (Network.iid (v.rest.erase i) (S.history (!b) k)).E
        fun u => (S.row (!b) k (v.rest.erase i) u).E
          fun p => S.wave e (!b) n (duplicate (S.insertAt b v i p) D) := by
  rw [S.wave_push]
  refine Law.E_congr _ fun v => sum_congr rfl fun i _ => ?_
  rw [← S.sample_pool (!b) k]
  rfl

end Scheme
end ThreeSat.Survey
