module
public import ThreeSat.Alarm.Identity
import all ThreeSat.Alarm.Identity
@[expose] public section


/-! At the variable end, neutrality and no active requests are
equivalent to a genuinely free choice. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant


def block (v : Focus) (f : Row ℝ) :=
  absent v.rest v.board (!same v) f

theorem block_eq (v : Focus) (f : Row ℝ) :
    block v f = ∏ i ∈ v.otherSign, (1-f i) := by
  have he : v.otherSign = v.rest.filter (fun i => v.board.sign i = !same v) := by
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨v.other_subset h,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩
  rw [he,prod_filter]; rfl

theorem trial_empty {v : Focus} (hv : Ready true v) (p : Rates) :
    (trials true v p false).mass (empty v.rest) = (field v p (same v)).val := by
  rw [trials,Law.mass,Law.E_given _ (cool_pos hv _)]
  have he : event true v false = silent v.rest v.board (!same v) := rfl
  rw [he,prob_silent (val_valid _),div_eq_iff (absent_range _ _ _ _).1.ne']
  refine Eq.trans ?_ (prob_both (val_valid p) v.rest v.board (same v))
  simp only [Law.mass,silent_both]
  apply Law.E_congr; intro x
  by_cases hx : empty v.rest x
  · have hh : silent v.rest v.board (!same v) x := fun i hi _ => hx i hi
    rw [ind_true hh,one_mul]; rfl
  · rw [ind_false hx,mul_zero]; exact (ind_false hx).symm

def responseAt (H : Advice) (v : Focus) (t : Row Hist) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1-block v (fun i => alarm H false k (t i))

theorem test_empty (H : Advice) {v : Focus} (hv : v.fits) (t : Row Hist)
    {x : Bits} (hx : event true v false x) (k : ℕ) :
    chain H act k (Survey.pos true v t .C x) =
    ind (empty v.rest x)*responseAt H v t k := by
  have hc := clear_act hv t hx
  by_cases he : empty v.rest x
  · have hh := quiet_act hv t he
    rw [ind_true he,one_mul]
    cases k with
    | zero => simp [chain,init,hc,hh,responseAt]
    | succ k =>
      simp only [chain,run,gate,if_true,hc,if_false,hh,responseAt,block_eq]
      refine congrArg ((1:ℝ)-·) (prod_congr rfl fun i hi => ?_)
      have hf := quiet_emit ((empty_plug hv x false).mpr ⟨rfl,he⟩)
        (mem_of_mem_erase (v.other_subset hi))
      change 1 - sendTest H false (clauseTest H k) (t i)
        (emit true v.board (plug v false x) i) = _
      rw [hf]
      rfl
  · have hh : act (Survey.pos true v t .C x).1 = some (same v) :=
      cool_act hv t hx false (by simp [he])
    cases k <;> simp [chain,init,run,gate,he,hc,hh]

def relay (H : Advice) (k : ℕ) (u : Inside) :=
  (field u.v u.p (same u.v)).val * responseAt H u.v u.t k

theorem site_step (H : Advice) (k : ℕ) (u : Inside) (hu : Ready true u.v) :
    (step true u .C).E (chain H act k) = relay H k u := by
  rw [relay,← trial_empty hu,Law.mass,← Law.E_mul]
  refine Law.E_congr_pos (trials true u.v u.p false)
    (f := fun x => chain H act k (Survey.pos true u.v u.t .C x)) ?_
  exact fun _ hx => test_empty H hu.fits u.t (trials_event (cool_pos hu _) hx) k

theorem alarm_site {J : Interior} (h : Supported J) (k : ℕ) (t : Hist) :
    alarm (advice J) true k t = (J true t).E (relay (advice J) k) :=
  Law.E_congr_pos (J true t) fun u hu => site_step (advice J) k u (h _ _ _ hu)

variable (S : Scheme) (n : ℕ)
theorem supported : Supported (S.estimated n) := by
  intro b x u hu
  obtain ⟨v,hv,rfl⟩ := (Law.atom_map_pos _ _ _).mp hu
  exact S.inside_ready (u := v) hv

theorem avg_le (k : ℕ) :
    (S.build n).avg true (demand (S.H n) act k) ≤
    (S.history true n).E (alarm (S.H n) true k) := by
  rw [avg,tags,keys,Frame.pairs,Law.E_joint,Law.E_prod]
  apply Law.E_mono; intro x
  exact Law.E_le _ fun y _ => Law.E_le _ fun s _ => charged (supported S n) k x s

end ThreeSat.Alarm
