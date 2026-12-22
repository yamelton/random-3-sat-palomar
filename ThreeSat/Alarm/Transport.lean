module
public import ThreeSat.Alarm.Quiet
import all ThreeSat.Alarm.Quiet
public import ThreeSat.Limits.Signs
import all ThreeSat.Limits.Signs
public import ThreeSat.Tree.Decay
import all ThreeSat.Tree.Decay
@[expose] public section


/-! Transport of first moments. Resampling the exterior at every
level entails only a one-level error against a Lipschitz test. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant

open MeasureTheory ThreeSat.Limits ThreeSat.Tree ThreeSat.Stability
open Binary.Construction

variable (S : Scheme) (n : ℕ)


def fresh (b : Bool) :=
  (S.tip b).bind fun v => (Network.iid v.rest (S.history (!b) n)).map
    fun t => (⟨v,t,S.guess (!b) n t⟩ : Inside)

def prediction (b : Bool) (x : Hist) := (S.estimate b n x).val
def tries (b : Bool) (k : ℕ) := alarm (S.H n) b k
def power (b : Bool) (i : ℕ) :=
  (S.history b n).E fun x => prediction S n b x ^ i
def multiplier (i : ℕ) (x : ℝ) := x^i*(1-x)
def flagged (b : Bool) (k i : ℕ) :=
  (S.history b n).E fun x => multiplier i (prediction S n b x) * tries S n b k x

theorem pred_ok (b : Bool) (x : Hist) : Valid (prediction S n b x) :=
  rate_valid _
theorem tries_ok (b : Bool) (k : ℕ) (x : Hist) : Valid (tries S n b k x) :=
  admissible _ _ _ _

theorem fresh_ready {b : Bool} {u : Inside}
    (hu : 0 < (fresh S n b).atom u) : Ready b u.v := by
  obtain ⟨v,hv,hh⟩ := (Law.atom_bind_pos _ _ _).mp hu
  obtain ⟨_,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hh
  exact Ready.of_tip hv

theorem transport (b : Bool) {g : Inside → ℝ} (hg : ∀ u, Ready b u.v → Valid (g u))
    {f : ℝ → ℝ} {C : ℝ} (hf : ∀ {x y : ℝ}, Valid x → Valid y → |f x-f y| ≤ C*|x-y|) :
    |(S.history b n).E (fun x =>
       f (prediction S n b x) * (S.estimated n b x).E g) -
     (fresh S n b).E (fun u => f (number b u) * g u)| ≤ C*S.spread b n := by
  have he : (fresh S n b).E (fun u => f (number b u)*g u) =
      (S.history b n).E (fun x => (S.estimated n b x).E fun u => f (number b u)*g u) :=
    (estimated_mean S n b (fun u => f (number b u)*g u)).symm
  rw [he,← Law.E_sub,Scheme.spread,← Law.E_scale]
  refine (Law.E_abs _ _).trans (Law.E_mono _ fun x => ?_)
  rw [← Law.E_scale,← Law.E_scale,← Law.E_sub]
  refine (Law.E_abs _ _).trans (Law.E_mono_pos _ fun u hu => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (hg u (supported S n b x u hu)).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hg u (supported S n b x u hu)).2).trans ?_
  rw [abs_sub_comm]
  exact hf (rate_valid _) (pred_ok _ _ _ _)

theorem power_error (b : Bool) (i : ℕ) :
    |power S n b i - (fresh S n b).E (fun u => (number b u).val^i)| ≤ i*S.spread b n := by
  simpa only [Law.E_const,mul_one] using! transport S n b (g := fun _ => 1)
    (fun _ _ => one_ok) (f := fun x => x^i) (fun hx hy => pow_lip hx hy i)

theorem test_lip {x y : ℝ} (hx : Valid x) (hy : Valid y) (i : ℕ) :
    |multiplier i x - multiplier i y| ≤ ((i:ℝ)+1)*|x-y| := by
  rw [multiplier,multiplier,add_mul,one_mul]
  refine (abs_sub_le _ (y^i*(1-x)) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul,abs_mul,abs_of_nonneg (complement hx).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (complement hx).2).trans (pow_lip hx hy i)
  · rw [← mul_sub,abs_mul,abs_of_nonneg (ok_pow hy i).1,sub_sub_sub_cancel_left,abs_sub_comm y x]
    exact mul_le_of_le_one_left (abs_nonneg _) (ok_pow hy i).2

theorem flagged_error (k i : ℕ) (b : Bool) {g : Inside → ℝ}
    (hg : ∀ u, Ready b u.v → Valid (g u))
    (he : ∀ x, tries S n b k x = (S.estimated n b x).E g) :
    |flagged S n b k i - (fresh S n b).E
      (fun u => multiplier i (number b u)*g u)| ≤ ((i:ℝ)+1)*S.spread b n := by
  simp only [flagged,he]
  exact transport S n b hg (fun hx hy => test_lip hx hy i)

end ThreeSat.Alarm


