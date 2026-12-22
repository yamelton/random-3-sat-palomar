module
public import CertifiedDecision
public import SPAnalysis.OrbitGrid
import all SPAnalysis.OrbitGrid
public meta import SPAnalysis.OrbitGrid
public import SPAnalysis.CheckedExpNeg
import all SPAnalysis.CheckedExpNeg
public meta import SPAnalysis.CheckedExpNeg
@[expose] public section


namespace SPA.Global
namespace Grid
set_option maxRecDepth 8000

def entryRef (t j : ℕ) : I :=
  if j=0 then one else expNeg (rat (-(j:ℤ)) (256^t))

def entryOK (t j : ℕ) : Bool :=
  let f := (expTables[t]!)[j]!
  let b := entryRef t j
  ok b && decide (0≤f.lo ∧ (toFine f).lo≤b.lo ∧ b.hi≤(toFine f).hi)

theorem expTable_test : ∀ t : Fin 5, ∀ j : Fin 256, entryOK t j=true := by record_decision

theorem fine_iff {g : Grid} {x : ℝ} : (toFine g).Contains x ↔ g.Contains x := by
  have rel : (2:ℝ)^(bits-gridBits)*(gridOne:ℝ)=(unit:ℝ) := by
    exact_mod_cast (show (2:ℤ)^(bits-gridBits)*gridOne=unit by decide)
  have eqn (u : ℤ) : (((u <<< (bits-gridBits)):ℤ):ℝ)/(unit:ℝ)=(u:ℝ)/(gridOne:ℝ) := by
    rw [Int.shiftLeft_eq,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,←rel]
    field_simp
  simp only [I.Contains,I.lower,I.upper,toFine,eqn,Contains]

theorem expTable_contains (t j : ℕ) (ht : t < 5) (hj : j < 256) :
    0≤(expTables[t]!)[j]!.lo ∧ ((expTables[t]!)[j]!).Contains (Real.exp (-(j:ℝ)/256^t)) := by
  have good := expTable_test ⟨t,ht⟩ ⟨j,hj⟩
  change entryOK t j=true at good
  simp only [entryOK,Bool.and_eq_true,decide_eq_true_eq] at good
  have base : (entryRef t j).Contains (Real.exp (-(j:ℝ)/256^t)) := by
    by_cases h : j=0
    · subst j
      simpa [entryRef,one] using I.contains_whole 1
    · have val := I.contains_expNeg (I.contains_rat (-(j:ℤ)) ((256:ℤ)^t) (by positivity))
        (by simpa [entryRef,h] using good.1)
      simpa [entryRef,h] using val
  refine ⟨good.2.1,fine_iff.mp ⟨?_,?_⟩⟩
  · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast good.2.2.1) I.unit_pos.le) base.1
  · exact le_trans base.2 (div_le_div_of_nonneg_right (by exact_mod_cast good.2.2.2) I.unit_pos.le)

noncomputable def value (u : ℤ) : ℝ := (u:ℝ)/(gridOne:ℝ)

theorem down_le (a b : ℤ) : value (downProduct a b) ≤ value a * value b := by
  have p := div_le_div_of_nonneg_right (floor_bound (a*b) gridBits) grid_pos.le
  change _ ≤ _ at p
  have G : (2:ℝ)^gridBits=(gridOne:ℝ) := by simp [gridOne]
  rw [G,Int.cast_mul] at p
  exact p.trans_eq (by unfold value; ring)

theorem le_up (a b : ℤ) : value a * value b ≤ value (upProduct a b) := by
  have p := div_le_div_of_nonneg_right (ceil_bound (a*b) gridBits) grid_pos.le
  have G : (2:ℝ)^gridBits=(gridOne:ℝ) := by simp [gridOne]
  rw [G,Int.cast_mul] at p
  exact le_trans (le_of_eq (by unfold value; ring)) p

theorem down_nonneg {a b : ℤ} (ha : 0≤a) (hb : 0≤b) : 0≤downProduct a b := by
  rw [downProduct,floorShift,Int.shiftRight_eq_div_pow]
  exact Int.ediv_nonneg (mul_nonneg ha hb) (by positivity : (0:ℤ)≤2^gridBits)

theorem pair_product {a b : Grid} {r s : ℝ} (ar : a.Contains r) (bs : b.Contains s)
    (aa : 0≤a.lo) (bb : 0≤b.lo) :
    (⟨downProduct a.lo b.lo,upProduct a.hi b.hi⟩ : Grid).Contains (r*s) := by
  have al : 0≤value a.lo := div_nonneg (by exact_mod_cast aa) grid_pos.le
  have bl : 0≤value b.lo := div_nonneg (by exact_mod_cast bb) grid_pos.le
  exact ⟨(down_le _ _).trans (mul_le_mul ar.1 bs.1 bl (al.trans ar.1)),
    (mul_le_mul ar.2 bs.2 (bl.trans bs.1) (al.trans (ar.1.trans ar.2))).trans (le_up _ _)⟩

end Grid
end SPA.Global
