module
public import ThreeSat.Explore.Fault
import all ThreeSat.Explore.Fault
public import ThreeSat.Explore.Survive
import all ThreeSat.Explore.Survive
public import ThreeSat.Encode.Transfer
import all ThreeSat.Encode.Transfer
@[expose] public section


/-! The limiting cost of the clauses at risk, with deterministic
reconstruction for each completed formula and conditioning on the marks. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

open ThreeSat.Encode
variable {T : Template} {F : Format T} {w : T.L.X → Option Bool}
    {x : T.Profile} {z : T.Config} {n m : ℕ} [NeZero n] [NeZero m]
    {c : Fin n → T.L.A} {d : Fin m → T.R.A} {f : Text n m}

open OAI.FixedClauseThreshold.Computability

namespace Shown

theorem energy_le (h : Shown F x z c d f) (hw : Protected F w) (k : ℕ) :
    energy (toFormula f) ≤
      ((clauses T x * 3 - pairs T x : ℕ):ℝ) + terminals F x + count T (supports F w k) x z := by
  obtain ⟨s,_,hs⟩ := Peel.count (toFormula f) (value w z c) (good F z d) k
  have he : clauseMinimum (toFormula f) ≤ (univ.filter fun a => ¬Hit s (toFormula f a)).card := by
    apply (relaxedMinimum_le _ _ s).trans
    unfold relaxedViolations
    exact card_le_card fun _ h' => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h').2⟩
  unfold energy
  exact_mod_cast he.trans (hs.trans (Nat.add_le_add h.faulty (h.survives_count hw k)))

end Shown

theorem energy_average (hx : T.room x) (hn : numVars T x = n) (hm : clauses T x = m)
    (hw : Protected F w) (k : ℕ) :
    (F.iidLaw x n m).expect energy ≤
      ((clauses T x * 3 - pairs T x : ℕ):ℝ) + terminals F x +
      (T.law x).E (fun z => (count T (supports F w k) x z:ℝ)) := by
  let C := ((clauses T x * 3 - pairs T x : ℕ):ℝ) + terminals F x
  have he : C + (T.law x).E (fun z => (count T (supports F w k) x z:ℝ)) =
      (T.law x).E (fun z => C + (count T (supports F w k) x z:ℝ)) := by simp
  rw [Format.iidLaw,Law.asFinite_E,he]
  simp only [paper,Format.pages,Encode.output,input,graphs,Law.E_map,Law.E_bind,Law.E_prod,showPage]
  apply Law.E_le
  intro c hc
  apply Law.E_le
  intro d hd
  apply Law.E_mono_pos
  intro z hz
  have hv := (T.support hx _).mp hz
  have hl := shuffle_pos hn hc
  have hr := shuffle_pos hm hd
  apply Law.E_le
  intro f hf
  exact Shown.energy_le ⟨hv,hl,hr,((F.sound hv).page hl hr).complete hf⟩ hw k

def risk (F : Format T) (w : T.L.X → Option Bool) (k : ℕ) :=
  terminalSum F + score T.L (supportRate F w k)

theorem Protected.energy (hw : Protected F w) (k : ℕ) : F.EnergyBound (risk F w k) := by
  intro N a h hs η hη
  have hu := (free_test F w k).count_limit h (Eventually.of_forall fun i => (hs i).2.1)
  have he := ((h.idle F).add (dot_nat h.first (terminalWidth F))).add hu
  rw [zero_add] at he
  filter_upwards [h.top.eventually (eventually_gt_atTop 0),
    he.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))]
    with i hi hb n m _ _ hn hm
  refine (div_le_div_of_nonneg_right (energy_average (hs i).2.1 hn hm hw k) hi.le).trans ?_
  rw [add_div,add_div]
  exact hb.le

end ThreeSat.Explore

