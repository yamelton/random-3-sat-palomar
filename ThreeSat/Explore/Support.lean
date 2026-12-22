module
public import ThreeSat.Explore.Site
import all ThreeSat.Explore.Site
public import ThreeSat.Explore.Relay
import all ThreeSat.Explore.Relay
@[expose] public section


/-! A branch survives a variable test when it is forced false or it
is free and receives support. The incoming slot is omitted at both
kinds of vertex. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

open ThreeSat.Encode
variable {T : Template} (F : Format T) (w : T.L.X → Option Bool)


def negates (y : T.L.X) (j : ℕ) := w y = some (!(F.sign (T.L.S.classOf y) j))
def opposite (y : T.L.X) (j : ℕ) :=
  (slots T.L y).filter fun k =>
    F.sign (T.L.S.classOf y) k = !(F.sign (T.L.S.classOf y) j)

theorem other (y : T.L.X) (j : ℕ) :
    opposite F y j ⊆ (slots T.L y).erase j := by
  intro k hk
  obtain ⟨hl,hh⟩ := mem_filter.mp hk
  refine mem_erase.mpr ⟨?_,hl⟩
  rintro rfl
  cases h : F.sign (T.L.S.classOf y) k <;> simp [h] at hh

def neighbours (V : Test L R) : Test R L :=
  fun q z => every (cross V) ((slots R (z.1.1 q.1)).erase q.2) q.1 z

def checkStar (V : Test T.L T.R) : Test T.L T.R :=
  fun p z => ∃ k ∈ opposite F (z.1.1 p.1) p.2, cross (neighbours V) (p.1,k) z

def branch : ℕ → Test T.L T.R
  | 0 => fun p z => negates F w (z.1.1 p.1) p.2 ∨ w (z.1.1 p.1) = none
  | k+1 => fun p z => negates F w (z.1.1 p.1) p.2 ∨
      (w (z.1.1 p.1) = none ∧ checkStar F (branch k) p z)

def supports (k : ℕ) : Test T.L T.R :=
  fun p z => w (z.1.1 p.1) = none ∧ branch F w k p z

def allRate (R : Face P) (a : P.I → ℝ) (y : R.X) (j : ℕ) :=
  ∏ k ∈ (slots R y).erase j, a (R.S.tag y k)

def starRate (f : T.L.X → ℕ → ℝ) (y : T.L.X) (j : ℕ) :=
  1 - ∏ k ∈ opposite F y j,
    (1 - mix T.R (allRate T.R (mix T.L f)) (T.L.S.tag y k))

def rate : ℕ → T.L.X → ℕ → ℝ
  | 0 => fun y j => if negates F w y j then 1 else if w y = none then 1 else 0
  | k+1 => fun y j => if negates F w y j then 1 else
      if w y = none then starRate F (rate k) y j else 0

def supportRate (k : ℕ) (y : T.L.X) (j : ℕ) := if w y = none then rate F w k y j else 0

theorem clause_test {V : Test L R} {p : L.X → ℕ → ℝ} (h : Branch V p) :
    Branch (neighbours V) (allRate R (mix L p)) := by
  intro J b hj y j _
  have hs : Site (L := R) (R := L) (fun v => neighbours V (v,j)) y
      ((slots R y).erase j) (allRate R (mix L p) y j) := by
    refine (h.relay.site y _).change (Subset.refl _) ?_
    intro v z he
    simp [neighbours,he]
  exact fun {_} {_} {_} {_} => hs J b hj

theorem check_test {V : Test T.L T.R} {p : T.L.X → ℕ → ℝ} (h : Branch V p)
    (y : T.L.X) (j : ℕ) :
    Site (L := T.L) (R := T.R) (fun v => checkStar F V (v,j)) y
      ((slots T.L y).erase j) (starRate F p y j) := by
  refine ((clause_test h).relay.any y (opposite F y j)).change (other F y j) ?_
  intro v z he
  simp [checkStar,he]

theorem branch_test (k : ℕ) : Branch (branch F w k) (rate F w k) := by
  induction k with
  | zero =>
    intro J b hj y j _
    have hs : Site (L := T.L) (R := T.R) (fun v => branch F w 0 (v,j)) y
        ((slots T.L y).erase j) (rate F w 0 y j) := by
      by_cases hn : negates F w y j
      · simp only [rate,if_pos hn]
        exact (yes _ _ _ _).change (Subset.refl _) fun v z he => by simp [branch,he,hn]
      by_cases hw : w y = none
      · simp only [rate,if_neg hn,if_pos hw]
        exact (yes _ _ _ _).change (Subset.refl _) fun v z he => by simp [branch,he,hw]
      · simp only [rate,if_neg hn,if_neg hw]
        exact (no _ _ _ _).change (Subset.refl _) fun v z he => by simp [branch,he,hn,hw]
    exact fun {_} {_} {_} {_} => hs J b hj
  | succ k ih =>
    intro J b hj y j _
    have hs : Site (L := T.L) (R := T.R) (fun v => branch F w (k+1) (v,j)) y
        ((slots T.L y).erase j) (rate F w (k+1) y j) := by
      by_cases hn : negates F w y j
      · simp only [rate,if_pos hn]
        exact (yes _ _ _ _).change (Subset.refl _) fun v z he => by simp [branch,he,hn]
      by_cases hw : w y = none
      · simp only [rate,if_neg hn,if_pos hw]
        exact (check_test F ih y j).change (Subset.refl _) fun v z he => by simp [branch,he,hn,hw]
      · simp only [rate,if_neg hn,if_neg hw]
        exact (no _ _ _ _).change (Subset.refl _) fun v z he => by simp [branch,he,hn,hw]
    exact fun {_} {_} {_} {_} => hs J b hj

theorem free_test (k : ℕ) : Branch (supports F w k) (supportRate F w k) := by
  intro J b hj y j h
  have hs : Site (L := T.L) (R := T.R) (fun v => supports F w k (v,j)) y
      ((slots T.L y).erase j) (supportRate F w k y j) := by
    by_cases hw : w y = none
    · rw [supportRate,if_pos hw]
      exact ((branch_test F w k).site y h).change (Subset.refl _) fun v z he => by
        simp [supports,he,hw]
    · rw [supportRate,if_neg hw]
      exact (no _ _ _ _).change (Subset.refl _) fun v z he => by simp [supports,he,hw]
  exact fun {_} {_} {_} {_} => hs J b hj

end ThreeSat.Explore
