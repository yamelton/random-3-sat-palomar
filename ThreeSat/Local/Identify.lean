module
public import ThreeSat.Local.Twin
import all ThreeSat.Local.Twin
@[expose] public section


/-! A disagreement between the variable-side B and C signals can
reach the boundary only along a support of the given depth. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}

open Plant

def refineSignal (H : Advice) (L : Message M) : ℕ → Message M
  | 0 => advance true H L
  | k+1 => advance true H (advance false H (refineSignal H L k))

def tie (L : Message M) : Message M := fun x s => L x (if s = .C then .B else s)

def Tied (L : Message M) := ∀ t, L t .C = L t .B

theorem tie_spec (L : Message M) : Tied (tie L) := by simp [Tied,tie]

theorem demand_ok (H : Advice) (w : Decision) (k : ℕ) (x s) : Valid (demand H w k x s) :=
  sent_ok _ _ (fun z => by
    unfold report
    split
    · exact chain_ok _ _ _ _
    · exact zero_ok) _ _

namespace Twins
variable {H : Advice} {w : Decision} (h : Twins H w)
include h

theorem forced_one (k : ℕ) (t : Hist) :
    sendTest H true (chain H w k) t .A = 1 := by
  rw [sendTest,← (H true t .A).E_const 1]
  apply Law.E_congr_pos
  intro z hz
  cases k <;> simp [chain,init,run,gate,h.forced _ _ hz]

theorem clear_eq (k : ℕ) (t : Hist) :
    sendTest H true (chain H w k) t .C = demand H w k t .C := by
  apply Law.E_congr_pos (H true t .C)
  intro z hz
  cases k <;> by_cases hw : w z.1 = none <;>
    simp [chain,init,run,gate,report,hw,h.clear _ _ hz]

theorem base (L : Message M) :
    Separated .B (advance true H L) (demand H w 0) := by
  intro t
  refine (h.vary t).test (inbox L) (fun z => report w z (chain H w 0 z)) ?_
  intro x y he
  by_cases hw : w y.1 = none
  · have hh := (Law.tv_range (inbox L x) (inbox L y)).2
    simpa [chain,report,init,hw,falseAt] using hh
  simp only [report,if_neg hw]
  exact (he.diff L).trans_eq (sum_eq_zero fun i hi =>
    he.eq L hi ((he.stable i hi).resolve_right (fun hr => hw hr.1)))

theorem reaches (L : Message M) (k : ℕ) :
    Separated .B (refineSignal H L k) (demand H w k) := by
  induction k with
  | zero => exact h.base L
  | succ k ih =>
    let q := sendTest H true (chain H w k)
    have hq : ∀ t s, Valid (q t s) := sent_ok H true (chain_ok H w k)
    have hb : Separated .B (refineSignal H L k) q :=
      fun t => (ih t).trans_eq (h.clear_eq k t).symm
    let r := sendTest H false (run w false q)
    have hr : ∀ t s, Valid (r t s) := sent_ok H false (run_ok w false hq)
    have ha : Separated .A (advance false H (refineSignal H L k)) r := by
      intro t
      exact (h.pass t).test (inbox (refineSignal H L k)) (run w false q) fun _ _ he =>
        he.bound w hq (h.forced_one k) hb
    intro t
    exact (h.vary t).test (inbox (advance false H (refineSignal H L k)))
      (fun z => report w z (run w true r z)) fun _ _ he => he.bound hr ha

theorem merge (G : Plant) (L : Message M) (k : ℕ) :
    G.deviation (inward true (refineSignal H L k)) (inward true (tie (refineSignal H L k))) ≤
      G.avg true (demand H w k) := by
  apply Law.E_mono
  rintro ⟨i,s⟩
  cases s
  · simpa [inward,tie,liftAt] using (demand_ok H w k (atSide true i) .A).1
  · simpa [inward,tie,liftAt] using (demand_ok H w k (atSide true i) .B).1
  · simpa [inward,tie,liftAt,Law.tv_comm] using h.reaches L k (atSide true i)

end Twins
end ThreeSat.Network
