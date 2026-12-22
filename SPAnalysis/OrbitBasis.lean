module
public import SPAnalysis.OrbitSecant
import all SPAnalysis.OrbitSecant
public import SPAnalysis.MomentQuadratureNodes
import all SPAnalysis.MomentQuadratureNodes
public import GlobalAudit.OrbitReference
import all GlobalAudit.OrbitReference
@[expose] public section


noncomputable section
open SurveyPropagation SurveyPropagation.Fourier
namespace SPA.Global.Reference
open ThreeBox Finset
set_option maxRecDepth 8000

def coef (n j h : ℕ) := (coefficient (Fourier.node n ((j:ℝ)/8)) h).re

def basis (s : Interp) (a : ℝ) (r : ℕ) : ℝ :=
  if s.l=s.u then (if s.l=r then a else 0)
  else if s.l=r then a/s.length*s.fromLeft
  else if s.u=r then a/s.length*s.fromRight else 0
def curve (h : ℕ) (s : Interp) (a : ℝ) (r : ℕ) : ℝ :=
  if s.l≠s.u ∧ s.prior=r then |a| * (curvatureRatio orders[s.l]! h orders[s.u]! orders[s.prior]!:ℝ) else 0

def basisMatrix (r i : ℕ) := ∑ j ∈ range 256,basis segments[j]! (coef (i/65) (i%65) (j+1)) r
def curveMatrix (r i : ℕ) := ∑ j ∈ range 256,curve (j+1) segments[j]! (coef (i/65) (i%65) (j+1)) r

theorem coeff_row (n j H : ℕ) : (coefficientRow n j H).size=H+1 ∧
    ∀ h≤H,(coefficientRow n j H)[h]!.Contains (coefficient (Fourier.node n ((j:ℝ)/8)) h) := by
  induction H with
  | zero =>
    refine ⟨rfl,?_⟩; intro h hh; obtain rfl : h=0 := by omega
    exact gridCoefficient_correct n j 0
  | succ H ih =>
    let prev := coefficientRow n j H
    let next := nextCoeff prev[H]! H n j
    change (prev.push next).size=H+1+1 ∧ _
    have sz : prev.size=H+1 := ih.1
    refine ⟨by simp [sz],?_⟩; intro h hh
    change (prev.push next)[h]!.Contains _
    rw [getElem!_pos _ h (by simp [sz]; omega)]
    by_cases lt : h < prev.size
    · rw [Array.getElem_push_lt lt,←getElem!_pos prev h lt]; exact ih.2 h (by omega)
    · obtain rfl : h=prev.size := by omega
      rw [Array.getElem_push_eq,sz]
      exact nextCoeff_correct n j H _ _ (ih.2 H le_rfl)

theorem segment_data (j : ℕ) (hj : j<256) :
    let s := segments[j]!
    let l := orders[s.l]!
    let u := orders[s.u]!
    let p := orders[s.prior]!
    s.l<64 ∧ s.u<64 ∧ s.prior<64 ∧
    (if s.l=s.u then l=j+1 else p<l ∧ l<j+1 ∧ j+1<u ∧ s.fromLeft=u-(j+1) ∧
      s.fromRight=(j+1)-l ∧ s.length=u-l ∧ qEncloses s.curvature (curvatureRatio l (j+1) u p)) := by
  simpa only [segmentTest,decide_eq_true_eq,Nat.add_sub_cancel] using segment_tests ⟨j,hj⟩

theorem basis_term {a : I} {v : ℝ} (h : a.Contains v) (j r : ℕ) (hj : j<256) :
    (basisTerm segments[j]! a r).Contains (basis segments[j]! v r) := by
  let s := segments[j]!
  have zeroI : zero.Contains (0:ℝ) := by simpa [zero] using I.contains_whole 0
  have test := (segment_data j hj).2.2.2
  change (basisTerm s a r).Contains (basis s v r)
  by_cases same : s.l=s.u
  · simp only [basisTerm,basis,if_pos same]; split <;> assumption
  · rw [if_neg same] at test
    have pos : 0<s.length := test.2.2.2.2.2.1 ▸ Nat.sub_pos_of_lt (test.2.1.trans test.2.2.1)
    simp only [basisTerm,basis,if_neg same]
    split
    · exact I.contains_scale (I.contains_overNat h pos) _
    · split
      · exact I.contains_scale (I.contains_overNat h pos) _
      · exact zeroI

theorem curve_term {a : I} {v : ℝ} (h : a.Contains v) (j r : ℕ) (hj : j<256) :
    (curveTerm segments[j]! a r).Contains (curve (j+1) segments[j]! v r) := by
  let s := segments[j]!
  change (curveTerm s a r).Contains (curve (j+1) s v r)
  simp only [curveTerm,curve,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i cond
    have test := (segment_data j hj).2.2.2
    change (if s.l=s.u then _ else _) at test
    rw [if_neg cond.1] at test
    exact I.contains_mul (I.contains_absI h) (contains_of_q test.2.2.2.2.2.2)
  · simpa [zero] using I.contains_whole 0

private theorem idx {X : Type} [Inhabited X] {N : ℕ} (f : Fin N → X) {i : ℕ} (hi : i < N) :
    (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by rw [getElem!_pos (Array.ofFn f) i (by simpa using hi),Array.getElem_ofFn]

theorem linear_entries (r i : ℕ) (hr : r < 64) (hi : i < 1235) :
    (refA r i).Contains (basisMatrix r i) ∧ (refC r i).Contains (curveMatrix r i) := by
  simp only [refA,refC,nodes,idx _ hi,node,idx _ hr]
  constructor
  · apply SiteQuadrature.packed_sum
    intro j hj
    exact basis_term ((coeff_row _ _ 256).2 (j+1) (by omega)).1 j r hj
  · apply SiteQuadrature.packed_sum
    intro j hj
    exact curve_term ((coeff_row _ _ 256).2 (j+1) (by omega)).1 j r hj

end SPA.Global.Reference
