module
public import SPAnalysis.Global
import all SPAnalysis.Global
public import SPAnalysis.Common
import all SPAnalysis.Common
@[expose] public section


noncomputable section
open Set

namespace SurveyPropagation

/-- The four-SAT computation covers a slightly larger interval than the theorem. -/
def panelCount (k : ℕ) : ℕ :=
  if k = 3 then 40 else if k = 4 then 16 else 1

private def cell (a h : ℝ) (i : ℕ) : Set ℝ := Icc (a+i*h) (a+(i+1)*h)

def panelRegion (k : ℕ) (i : Fin (panelCount k)) : Set ℝ :=
  if k = 3 then domain k ∩ cell (21/5) (1/500) i
  else if k = 4 then domain k ∩ cell (909/100) (2001/16000) i
  else domain k

theorem panelRegion_closed (k : ℕ) (i : Fin (panelCount k)) : IsClosed (panelRegion k i) := by
  unfold panelRegion domain cell
  split_ifs <;> first | exact isClosed_Icc.inter isClosed_Icc | exact isClosed_Icc

theorem panelRegion_convex (k : ℕ) (i : Fin (panelCount k)) : Convex ℝ (panelRegion k i) := by
  unfold panelRegion domain cell
  split_ifs <;> first | exact (convex_Icc _ _).inter (convex_Icc _ _) | exact convex_Icc _ _

private theorem cells_cover {a h t : ℝ} {n : ℕ} (ha : a ≤ t) (hu : t ≤ a+(n+1)*h) :
    ∃ i : Fin (n+1), t ∈ cell a h i := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    simpa [cell] using And.intro ha hu
  | succ n ih =>
    by_cases mid : t ≤ a+((n:ℝ)+1)*h
    · obtain ⟨i, hi⟩ := ih mid
      exact ⟨i.castSucc,hi⟩
    · refine ⟨Fin.last (n+1),?_⟩
      simpa [cell,Nat.cast_add_one] using And.intro (le_of_not_ge mid) hu

/-- The finite closed intervals used in the paper cover precisely the stated
density domain, including both of its endpoints. -/
theorem panelRegion_cover (k : ℕ) (hk : 2 < k) :
    (⋃ i : Fin (panelCount k), panelRegion k i) = domain k := by
  ext t
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    unfold panelRegion at hi
    split_ifs at hi <;> first | exact hi.1 | exact hi
  · intro ht
    apply mem_iUnion.mpr
    by_cases h3 : k = 3
    · subst k
      have b : 21/5 ≤ t ∧ t ≤ 21/5+((39:ℕ)+1:ℝ)*(1/500) := by
        norm_num [domain,leftDensity,rightDensity] at ht ⊢
        exact ht
      obtain ⟨i, hi⟩ := cells_cover (n := 39) b.1 b.2
      refine ⟨i,?_⟩
      simpa [panelRegion] using And.intro ht hi
    by_cases h4 : k = 4
    · subst k
      have hh : 16*Real.log 2-2 ≤ t ∧ t ≤ 16*Real.log 2 := by
        norm_num [domain,leftDensity,rightDensity] at ht ⊢; exact ht
      have lo : 909/100 ≤ t := by linarith only [hh.1,Real.log_two_gt_d9]
      have hi : t ≤ 909/100+((15:ℕ)+1:ℝ)*(2001/16000) := by linarith only [hh.2,Real.log_two_lt_d9]
      obtain ⟨i, hi⟩ := cells_cover (n := 15) lo hi
      refine ⟨i,?_⟩
      simpa [panelRegion] using And.intro ht hi
    have positive : 0 < panelCount k := by simp [panelCount,h3,h4]
    exact ⟨⟨0,positive⟩,by simpa [panelRegion,h3,h4] using ht⟩

/-- Closedness is taken in the space of laws on the half-open message interval.
The inverse cap includes the integrability requirement. -/
theorem Common.closed_inClass (k : ℕ) : IsClosed {x : Law | Common.inClass k x} := by
  have eqn : {x : Law | Common.inClass k x} =
      {x | (1-Common.p k)/2 ≤ moment x 1} ∩
      (⋂ h : ℕ, ⋂ (_ : 1 ≤ h), {x : Law | moment x h ≤ Common.b k h}) ∩
      {x : Law | finiteInverse x ∧ inverseMoment x ≤ 11/4} := by
    ext x
    simp [Common.inClass,and_assoc]
  rw [eqn]
  exact ((isClosed_le continuous_const (moment_continuous 1)).inter
    (isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_le (moment_continuous h) continuous_const)).inter
    (inverse_cap_closed _)

end SurveyPropagation
