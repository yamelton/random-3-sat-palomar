module
public import ThreeSat.Binary.Criterion
import all ThreeSat.Binary.Criterion
@[expose] public section


/-! Exact support recursion at the neutral state. Its first moments
will suffice even though a full extension is resampled at every step. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant


def clauseTest (H : Advice) (k : ℕ) :=
  run act false (sendTest H true (chain H act k))

def alarm (H : Advice) (b : Bool) (k : ℕ) (x : Hist) :=
  if b then sendTest H true (chain H act k) x .C
  else sendTest H false (clauseTest H k) x .C

theorem admissible (H : Advice) (b : Bool) (k : ℕ) (x : Hist) : Valid (alarm H b k x) := by
  cases b
  · exact sent_ok H false (run_ok act false (sent_ok H true (chain_ok _ _ k))) x .C
  · exact sent_ok H true (chain_ok _ _ k) x .C

theorem charged {J : Interior} (h : Supported J) (k : ℕ) (t : Hist) (s : State) :
    demand (advice J) act k t s ≤ alarm (advice J) true k t := by
  have hn := (admissible (advice J) true k t).1
  cases s
  · refine le_trans ?_ hn
    refine Law.E_le _ fun z hz => ?_
    have he := (twins h).forced t z hz
    simp [report,show act z.1 ≠ none by rw [show act z.1 = _ from he]; simp]
  · refine le_trans ?_ hn
    apply Law.E_le
    intro z hz
    obtain ⟨u,hu,hh⟩ := (Law.atom_bind_pos _ _ _).mp hz
    obtain ⟨x,hx,rfl⟩ := (Law.atom_map_pos (trials true u.v u.p false)
      (Survey.pos true u.v u.t .B) _).mp hh
    have hv := h true t u hu
    have he := cool_act hv.fits u.t (trials_event (cool_pos hv _) hx) true (by simp)
    change (if act ((u.v.board,u.t),emit true u.v.board (plug u.v true x)) = none then _ else 0) ≤ 0
    rw [he,if_neg (by simp)]
  · apply Law.E_mono
    intro z
    unfold report
    split
    · exact le_rfl
    · exact (chain_ok _ _ _ _).1

def covered (x d : ℝ) := x+(1-x)*d

theorem covered_range {p d : ℝ} (hp : Valid p) (hd : Valid d) : Valid (covered p d) := by
  unfold covered
  exact ⟨add_nonneg hp.1 (mul_nonneg (complement hp).1 hd.1),
    by nlinarith only [hp.2,hd.2]⟩

theorem clause_bits {v : Focus} (hv : Ready false v) (p : Rates) (d : Row ℝ) :
    (1-(send false v p).val) * (trials false v p false).E
        (fun x => ∏ i ∈ v.rest, if x i then (1:ℝ) else d i) =
    (∏ i ∈ v.rest, covered (val p i) (d i)) - (send false v p).val := by
  have he := prob_event hv p false
  change _ = 1*(1-(send false v p).val) at he
  rw [one_mul] at he
  rw [← he,trials,Law.mass_E_given]
  let f (x : Bits) := ∏ i ∈ v.rest, if x i then (1:ℝ) else d i
  have hh (x : Bits) :
      ind (event false v false x)*f x = f x - ind (full v.rest x) := by
    change ind (¬full v.rest x)*f x = _
    by_cases h : full v.rest x
    · have hp : f x = 1 := prod_eq_one fun i hi => if_pos (h i hi)
      simp [hp,h]
    · simp [h]
  refine Eq.trans (Law.E_congr _ hh) ?_
  rw [Law.E_sub,send_false hv,← prob_full (val_valid p) v.rest]
  refine congrArg (· - (bits v.rest (val p)).mass (full v.rest)) ?_
  unfold bits f
  rw [Law.batch_prod v.rest _ (fun i (y : Bool) => if y then (1:ℝ) else d i)]
  simp [Scale.coin_E (val_valid p _),covered]

def raise (f : Hist → ℝ) (u : Inside) :=
  ((∏ i ∈ u.v.rest, covered (val u.p i) (f (u.t i))) - (number false u).val) /
    (1-(number false u).val)

theorem clause_step {H : Advice} (h : Twins H act) (k : ℕ) (u : Inside)
    (hu : Ready false u.v) :
    (step false u .C).E (clauseTest H k) = raise (alarm H true k) u := by
  refine Eq.trans (b := (trials false u.v u.p false).E
    (fun x => ∏ i ∈ u.v.rest, if x i then (1:ℝ) else alarm H true k (u.t i))) ?_
    ((eq_div_iff (sub_pos.mpr (number false u).2.2).ne').mpr
      ((mul_comm _ _).trans (clause_bits hu u.p (fun i => alarm H true k (u.t i)))))
  refine Law.E_congr (trials false u.v u.p false) (f := fun x =>
    clauseTest H k (Survey.pos false u.v u.t .C x)) ?_
  intro x
  change (∏ i ∈ u.v.rest, sendTest H true (chain H act k)
    (u.t i) (emit false u.v.board (plug u.v false x) i)) = _
  apply prod_congr rfl
  intro i hi
  rw [cl_empty hu.fits hi]
  split
  · exact h.forced_one _ _
  · rfl

theorem alarm_clause {J : Interior} (h : Supported J) (k : ℕ) (t : Hist) :
    alarm (advice J) false k t = (J false t).E (raise (alarm (advice J) true k)) := by
  exact Law.E_congr_pos (J false t) fun u hu => clause_step (twins h) k u (h _ _ _ hu)

end ThreeSat.Alarm
