module
public import SPAnalysis.ThreeAccum
import all SPAnalysis.ThreeAccum
public import SPAnalysis.ThreeSamples
import all SPAnalysis.ThreeSamples
@[expose] public section


noncomputable section
open SurveyPropagation.Fourier
namespace SPA.ThreeLeft
open MomentQuadrature
set_option maxRecDepth 10000
attribute [local irreducible] data horizon

def rawImage : Array I := forIn (m:=Id) [:33] (Array.replicate R zero) fun n a => .yield (modeAccum n data[n]!.2 a)
def approxTerm (i n j : ℕ) := surrogate n j (i+1) data[n]!.2[j]! (amplitude n j)
def exactTerm (i n j : ℕ) := amplitude n j*((i+1:ℕ):ℝ)*actualReal n j (i+1)
def approxSum (i : ℕ) := ∑ n ∈ Finset.range 33,∑ j ∈ Finset.range 1025,approxTerm i n j
def exactSum (i : ℕ) := ∑ n ∈ Finset.range 33,∑ j ∈ Finset.range 1025,exactTerm i n j

theorem mode_contains (n : ℕ) (hn : n<33) {a : Array I} (sz : a.size=R) {v : ℕ → ℝ}
    (inc : ∀ i < R,a[i]!.Contains (v i*G)) :
    let out := modeAccum n data[n]!.2 a
    out.size=R ∧ ∀ i < R,out[i]!.Contains ((v i+∑ j ∈ Finset.range 1025,approxTerm i n j)*G) := by
  let P (j : ℕ) (s : Array I) := s.size=R ∧ ∀ i < R,s[i]!.Contains ((v i+∑ z ∈ Finset.range j,approxTerm i n z)*G)
  have init : P 0 a := ⟨sz,by simpa [P] using inc⟩
  apply bounded_range 1025 P _ a init
  intro j hj s hs
  have next := column_contains n j hs.1 hs.2 (sample hn hj).2.1
  refine ⟨next.1,?_⟩; intro i hi
  simpa only [approxTerm,Finset.sum_range_succ,add_assoc] using next.2 i hi

theorem raw_contains {i : ℕ} (hi : i<R) : rawImage[i]!.Contains (approxSum i*G) := by
  let P (n : ℕ) (s : Array I) := s.size=R ∧ ∀ j < R,s[j]!.Contains
    ((∑ a ∈ Finset.range n,∑ b ∈ Finset.range 1025,approxTerm j a b)*G)
  have init : P 0 (Array.replicate R zero) := by
    refine ⟨by simp,?_⟩; intro j hj
    simpa [getElem!_pos,hj,zero] using I.contains_whole 0
  have next (n : ℕ) (hn : n<33) (s : Array I) (hs : P n s) : P (n+1) (modeAccum n data[n]!.2 s) := by
    have v := mode_contains n hn hs.1 hs.2
    exact ⟨v.1,fun j hj => by simpa only [Finset.sum_range_succ (fun a => ∑ b ∈ Finset.range 1025,approxTerm j a b) n] using v.2 j hj⟩
  exact (bounded_range 33 P _ _ init next).2 i hi

theorem rounded_sum_error {i : ℕ} (hi : i<R) : |approxSum i-exactSum i|≤(33*1025:ℝ)/tolerance := by
  have row (n : ℕ) (hn : n<33) : |(∑ j ∈ Finset.range 1025,approxTerm i n j)-(∑ j ∈ Finset.range 1025,exactTerm i n j)|≤
      (1025:ℝ)/tolerance := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _j ∈ Finset.range 1025,(1:ℝ)/tolerance := by
          apply Finset.sum_le_sum; intro j hj
          have jj := Finset.mem_range.mp hj
          obtain ⟨_,box,p,up⟩ := sample hn jj
          exact surrogate_error (n:=n) (j:=j) (by omega) (by omega) (by omega : 0 < i+1) (by omega) box p up
         _ = _ := by simp <;> ring
  unfold approxSum exactSum; rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _n ∈ Finset.range 33,(1025:ℝ)/tolerance := Finset.sum_le_sum fun n h => row n (Finset.mem_range.mp h)
       _ = _ := by simp <;> ring

private theorem moment_live {n j : ℕ} (nz : ¬(n=0 ∧ j=0)) (i : ℕ) :
    momentValue rate warnings i n j=exactTerm i n j := by
  have rep : continuousMomentMode i n ((j:ℝ)/16)=signedCoefficient i (n,(j:ℝ)/16) := by
    by_cases z : n=0
    · apply mode_value; exact div_ne_zero (by exact_mod_cast (show j≠0 by omega)) (by norm_num)
    · simp [continuousMomentMode,z]
  simp only [momentValue,rep,exactTerm,actualReal,amplitude,if_neg nz,signedCoefficient,Nat.cast_add_one]; ring

theorem exact_sum_mesh (i : ℕ) :
    exactSum i+momentValue rate warnings i 0 0=finiteMesh (dampedMomentCell rate warnings i 32) 16 1024 := by
  rw [←moment_sum_eq_mesh,exactSum]
  let origin := momentValue rate warnings i 0 0
  have cell (n j : ℕ) : momentValue rate warnings i n j =
      exactTerm i n j + if n=0 then (if j=0 then origin else 0) else 0 := by
    by_cases z : n=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := z; simp only [exactTerm,amplitude,if_true,true_and,zero_mul,zero_add,origin]
    · rw [moment_live z]
      by_cases h : n=0 <;> simp [h,show n=0 → j≠0 by omega]
  conv_rhs => tactic => simp_rw [cell,Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel,origin]

end SPA.ThreeLeft
