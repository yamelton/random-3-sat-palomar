module
public import ThreeSat.Alarm.Site
import all ThreeSat.Alarm.Site
@[expose] public section


/-! Conditional survival at a free variable is propagated with the
unconditional free probability as its weight. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant

open MeasureTheory ThreeSat.Limits ThreeSat.Tree ThreeSat.Stability

variable {S : ℕ → Scheme} {r B τ : ℝ} {T : Process} {L : Branch T} {k : ℕ}


def square (z : StarData) : Stability.Pair := (z.1,z.2.1)
def keep (b : Bool) (z : StarData) := if b then 1-M z else 1
def survive (b : Bool) (z : StarData) := fieldFree (square z)*keep b z
def reward (b : Bool) (i : ℕ) (z : StarData) :=
  root (A z) (C z) ^ i * survive b z

@[fun_prop] theorem square_meas : Measurable square := by unfold square; fun_prop
@[fun_prop] theorem survive_meas (b : Bool) : Measurable (survive b) := by
  unfold survive keep
  cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> fun_prop

theorem survive_valid (b : Bool) (z : StarData) : Valid (survive b z) := by
  refine ok_mul ⟨(legal _).free_pos.le,(sub_le_self _ (legal _).right).trans
    (sub_le_self _ (legal _).first.1)⟩ ?_
  cases b
  · exact one_ok
  · exact complement (hm _)

theorem identity (b : Bool) (z : StarData) :
    Stability.norm (A z) (C z)*survive b z = A z*(C z*keep b z) := by
  change _ * (free (root (A z) (C z)) (root (C z) (A z))*keep b z) = _
  rw [← mul_assoc,free_eq (ha z) (hc z),mul_div_cancel₀ _ (norm_pos (ha z) (hc z)).ne',mul_assoc]

theorem reward_eq (b : Bool) (i : ℕ) (z : StarData) :
    multiplier i (message (square z)) * (A z * keep b z) = reward b i z := by
  change (root (A z) (C z)^i * (1-root (A z) (C z))) * _ = _
  rw [one_sub_root (ha z) (hc z),reward]
  apply mul_left_cancel₀ (norm_pos (ha z) (hc z)).ne'
  have hh := identity b z
  have he := mul_div_cancel₀ (C z) (norm_pos (ha z) (hc z)).ne'
  linear_combination (root (A z) (C z)^i * (A z * keep b z))*he -
    (root (A z) (C z)^i)*hh

def phase (b : Bool) (k : ℕ) := if b then k+1 else 0
def next (b : Bool) (L : Branch T) := if b then L.step else start T

theorem finite_reward (S : Scheme) (n k : ℕ) (b : Bool) (i : ℕ) :
    |flagged S n true (phase b k) i - (summary S n k).E (reward b i)| ≤
      ((i:ℝ)+1)*S.spread true n := by
  have hh (u : Inside) (hu : Ready true u.v) : Valid (relay (S.H n) (phase b k) u) := by
    rw [← site_step _ _ _ hu]
    exact ok_mean _ (chain_ok _ _ _)
  have he (u : Inside) :
      multiplier i (number true u) * relay (S.H n) (phase b k) u =
      reward b i (record S n k u) := by
    rw [← reward_eq]
    cases b <;> rfl
  have ht := flagged_error S n (phase b k) i true hh (alarm_site (supported S n) _)
  simp_rw [he] at ht
  exact ht

theorem limiting_reward (L : Branch T) (b : Bool) (i : ℕ) :
    Mean L.star (reward b i) (mass (next b L) i) := by
  cases b
  · have hh : L.star.map (fun x => seed (square x)) = (start T).law := by
      change L.star.map (seed ∘ square) = _
      rw [← Measure.map_map seed_meas square_meas]
      exact congrArg (fun μ => Measure.map seed μ) L.star_map
    exact (mean_pull (seed_meas.comp square_meas) hh (mass_mean _ _)).congr
      (by intro z; simp only [reward,survive,keep,Bool.false_eq_true,if_false,mul_one]; rfl)
  · exact mean_pull node_meas (show L.star.map node = L.step.law from rfl) (mass_mean _ _)

variable (h : Family S r B τ) (hs : Standard S T)
include h hs

theorem tracks_reward (L : Branch T) (b : Bool) (hh : b = true → Follows S k L) (i : ℕ) :
    Tracks (fun n => summary (S n) n k) L.star (reward b i) := by
  have hz := site_fields h hs L k
  have hm' : Bimoment (fun n => summary (S n) n k) L.star A C (fun z => C z * keep b z) := by
    cases b
    · exact hz.right
    · exact (hz.right.sub (site_silent h hs (hh rfl))).congr
        (by intro z; simp only [keep,if_true,mul_one_sub,mul_one])
  have ht := Bimoment.divide ma mc ha hc hz (survive_meas b) (survive_valid b)
    (hm'.left.congr fun z => (identity b z).symm)
  exact (Bimoment.raised ma mc ha hc hz (survive_meas b) (survive_valid b) ht i).zero

theorem propagation (L : Branch T) (b : Bool) (hh : b = true → Follows S k L) :
    Follows S (phase b k) (next b L) := by
  intro i
  exact near ((tracks_reward h hs L b hh i).limit (limiting_reward L b i))
    ((h.spread true).scale ((i:ℝ)+1)) (fun n => finite_reward (S n) n k b i)

theorem follows (k : ℕ) : Follows S k (layer T k) := by
  induction k with
  | zero => exact propagation (k := 0) h hs (start T) false (by simp)
  | succ k ih => exact propagation h hs (layer T k) true (fun _ => ih)

end ThreeSat.Alarm
