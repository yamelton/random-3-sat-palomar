module
public import TrackPanels.Family
import all TrackPanels.Family
public import SPAnalysis.OrbitDomain
import all SPAnalysis.OrbitDomain
@[expose] public section


/-! Domain checks via outward and inward rounding of the 64 printed endpoints. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open PanelChecks (Panel Panels)
open SurveyPropagation.TrialLaw (Face panelFaces faceLow faceHigh)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {k i j : ℕ}

theorem q_of_real {v : I} {a : ℚ} (h : v.Contains (a:ℝ)) : qEncloses v a := by
  rw [I.Contains,←cast_qLo,←cast_qHi] at h
  exact ⟨Rat.cast_le.mp h.1,Rat.cast_le.mp h.2⟩

theorem q_rat {d : ℕ} (a : ℕ) (hd : 0 < d) :
    qEncloses (rat a d) ((a:ℚ)/d) := by
  apply q_of_real
  simpa only [Rat.cast_div,Rat.cast_natCast,Int.cast_natCast] using
    I.contains_rat a d (by exact_mod_cast hd)

theorem unit_pos : (0:ℚ) < unit := by exact_mod_cast I.int_unit_pos

theorem q_endpoint (k i : ℕ) : qEncloses (endpoint k i) (cellStart k i) := by
  have hn : cellStart k i = (num k i:ℚ) / dens k := by
    by_cases h : k=3 <;> simp [cellStart,num,offset,step,dens,h]
  rw [hn]
  exact q_rat _ (by unfold dens; split <;> decide)

theorem cell_pos (k i : ℕ) : (0:ℚ) < cellStart k i := by
  unfold cellStart
  split <;> positivity

theorem q_cap (k : ℕ) : qEncloses (inverseCap k) (groupCap k) := by
  apply q_of_real
  by_cases hk : k=3
  · simpa [groupCap,inverseCap,hk] using I.contains_rat 14 3 (by decide)
  · simpa [groupCap,inverseCap,hk] using I.contains_whole 5

theorem fits (k i : ℕ) (hj : j<64) : faceFits (domain k i) D (faces k i) j := by
  simp only [faceFits,domain,faces_get k i hj,outer_get _ hj,inner_get _ hj]
  let p := row k i
  have low : qEncloses (lo p j) ((p.lower[j]!:ℚ)/D) := q_rat _ (by decide)
  have high : qEncloses (hi p j) ((p.upper[j]!:ℚ)/D) := q_rat _ (by decide)
  simp only [qLo,qHi,outside,inside]
  simp only [qEncloses,qLo,qHi] at low high
  refine ⟨trivial,low.1,high.2,low.2,high.1,?_⟩
  change (lo p j).hi ≤ 0 → (p.lower[j]!:ℚ)/D = 0
  intro l
  exact le_antisymm (low.2.trans (div_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast l) unit_pos.le)) (by positivity)

theorem Valid.domainPassed (v : Valid k) (h : i < count k) : domainTest k i = true := by
  simp only [domainTest,v.family,v.prints h,domain_get h,decide_eq_true_eq]
  exact ⟨by simpa [domains] using h,rfl,faces_size _ _,by simp [domain,outer],
    q_endpoint k i,q_endpoint k (i+1),q_cap k,(v.passes h).2.2.2,fun j => fits k i j.isLt⟩

theorem Valid.domainAll (v : Valid k) : (List.range (count k)).all (domainTest k) = true :=
  List.all_eq_true.mpr fun _ h => v.domainPassed (List.mem_range.mp h)

theorem domainEvidence (a : Valid 3) (b : Valid 4) :
    decide ((List.range 40).all (domainTest 3)=true ∧
      (List.range 16).all (domainTest 4)=true) = true :=
  decide_eq_true ⟨a.domainAll,b.domainAll⟩

#print axioms domainEvidence
end TrackPanels


