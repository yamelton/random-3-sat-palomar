module
public import SPAnalysis.ThreeLeftCheck
import all SPAnalysis.ThreeLeftCheck
public import SPAnalysis.PrintedMomentRows
import all SPAnalysis.PrintedMomentRows
public import SPAnalysis.FiveZero
import all SPAnalysis.FiveZero
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.ThreeLeft
open SiteQuadrature MomentQuadrature
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] data images residual retained

def alpha := (bracket 3).1.toNNReal
def rate := countRate 3 alpha
def trial := printedLaw row3 (by simp [trials])
def warnings := printedWarnings row3 (by simp [trials]) (by decide)
def amplitude (n j : ℕ) : ℝ := if n=0 ∧ j=0 then 0 else
  density n ((j:ℝ)/16)*damping rate warnings n ((j:ℝ)/16)/(if j=0 then 64 else 32)

theorem tests :
    ((data.all fun p => p.1.all ok && p.2.all (fun w => ok w && 0≤w.lo && w.hi≤6*unit))=true) ∧
    (retained row3 row3.left 32).2=true ∧
    atMost (fieldCap (products (atoms row3) 2) (overNat (scale row3.left 3) 2)) (rat 8 5)=true ∧
    below (add (add (retained row3 row3.left 32).1
      (add (overNat data[32]!.1[0]! (33*2^32)) (rat 1 (10^18))))
      (divPos (mul (scale row3.left 3) (residual (images data))) (rat 2 100))) zero=true := by
  have h := left_test
  simp only [passed,Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem at_mode {n : ℕ} (hn : n<33) :
    data[n]! = weights (overNat (scale row3.left 3) 2) (marksFor row3) n := by
  unfold data; simp [getElem!_pos,hn,marksFor,trialProducts,row3]

theorem rate_box : (overNat (scale row3.left 3) 2).Contains (rate:ℝ) := by
  have a := exact_left row3 (by simp [trials]) (by decide)
  simpa [rate,countRate,alpha,mul_comm] using! I.contains_overNat (I.contains_scale a 3) (by decide : 0<2)

theorem sample {n j : ℕ} (hn : n<33) (hj : j<1025) :
    data[n]!.1[j]!.Contains (damping rate warnings n ((j:ℝ)/16)) ∧
    data[n]!.2[j]!.Contains (amplitude n j) ∧ 0≤amplitude n j ∧ data[n]!.2[j]!.hi≤6*unit := by
  have sz : n<data.size := by simpa [data] using hn
  have good := Array.all_eq_true.mp tests.1 n sz
  rw [←getElem!_pos data n sz] at good
  obtain ⟨ps,ws⟩ := Bool.and_eq_true_iff.mp good
  have ix : j<data[n]!.2.size := by rw [at_mode hn]; simpa [weights] using hj
  have w := Array.all_eq_true.mp ws j ix
  rw [←getElem!_pos data[n]!.2 j ix] at w
  simp only [Bool.and_eq_true,decide_eq_true_eq] at w
  rw [at_mode hn] at ps ⊢
  let rr := overNat (scale row3.left 3) 2
  let pp := (columns (marksFor row3) n).map (damp rr)
  have de := column_samples row3 (by simp [trials]) (by decide) n rate rate_box ps j hj
  change pp[j]!.Contains _ at de
  have eqn : (weights rr (marksFor row3) n).2[j]! = nodeWeight pp n j := by simp [weights,pp,getElem!_pos,hj]
  have orig : (SiteQuadrature.weight 0 0).Contains 0 := by
    simpa only [SiteQuadrature.weight,if_true,Int.cast_zero] using! I.contains_whole 0
  have mass : (nodeWeight pp n j).Contains (amplitude n j) := by
    by_cases atZero : n=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := atZero
      have h := I.contains_overNat (I.contains_mul orig de) (by decide : 0<64)
      simpa [nodeWeight,amplitude] using h
    · have q := I.contains_mul (weight_contains n j (by omega) (by omega)) de
      by_cases j0 : j=0
      · have nz : n≠0 := by omega
        simpa [nodeWeight,amplitude,nz,j0] using! I.contains_overNat q (by decide : 0<64)
      · simpa [nodeWeight,amplitude,atZero,j0] using! I.contains_overNat q (by decide : 0<32)
  rw [←eqn] at mass
  have p0 : 0≤(data[n]!.2[j]!).lower := div_nonneg (by exact_mod_cast w.1.2) I.unit_pos.le
  rw [at_mode hn] at p0 w
  exact ⟨de,mass,p0.trans mass.1,w.2⟩

end SPA.ThreeLeft
