module
public import SPAnalysis.CheckedLogRange
import all SPAnalysis.CheckedLogRange
public import SPAnalysis.GramCellDensity
import all SPAnalysis.GramCellDensity
public import EndpointAudit.MarkGuards
import all EndpointAudit.MarkGuards
@[expose] public section


noncomputable section
open SurveyPropagation.Fourier
namespace SPA
set_option maxRecDepth 8000

private def decayStep (base : I) (j : ℕ) (a : Array I) := a.push
  (if j%2=0 then mul a[j/2]! a[j/2]! else mul a[j-1]! base)

theorem printed_decay : decayGrid.size=1025 ∧ ∀ j≤1024,decayGrid[j]!.Contains (Real.exp (-Real.pi*((j:ℝ)/16))) := by
  let base := expNeg (neg (overNat pi 16))
  let f (j : ℕ) := Real.exp (-Real.pi*((j:ℝ)/16))
  have hb : base.Contains (f 1) := by
    have h := I.contains_expNeg (I.contains_neg (I.contains_overNat I.contains_pi (by decide : 0<16))) printed_mesh_guards.1
    convert h using 2; dsimp [f]; push_cast; ring
  have prod (x y : ℕ) : f x * f y=f (x+y) := by dsimp [f]; rw [←Real.exp_add]; congr 1; push_cast; ring
  let P (j : ℕ) (a : Array I) := 0<j ∧ a.size=j ∧ ∀ i<j,a[i]!.Contains (f i)
  have init : P 1 #[one] := by
    refine ⟨by decide,rfl,?_⟩; intro i hi; obtain rfl : i=0 := by omega
    simpa [f,one] using I.contains_whole 1
  have step (j : ℕ) (a : Array I) (h : P j a) : P (j+1) (decayStep base j a) := by
    obtain ⟨pos,size,old⟩ := h
    let v := if j%2=0 then mul a[j/2]! a[j/2]! else mul a[j-1]! base
    have fresh : v.Contains (f j) := by
      by_cases even : j%2=0
      · simp only [v,if_pos even]
        simpa only [prod,show j/2+j/2=j by omega] using I.contains_mul (old (j/2) (by omega)) (old (j/2) (by omega))
      · simp only [v,if_neg even]
        simpa only [prod,show j-1+1=j by omega] using I.contains_mul (old (j-1) (by omega)) hb
    refine ⟨by omega,by simp [decayStep,size],?_⟩
    intro i hi; change (a.push v)[i]!.Contains _
    rw [getElem!_pos _ i (by simp [size]; omega)]
    by_cases lt : i<a.size
    · rw [Array.getElem_push_lt lt,←getElem!_pos a i lt]; exact old _ (size ▸ lt)
    · obtain rfl : i=a.size := by omega
      rw [Array.getElem_push_eq,size]; exact fresh
  have rep : decayGrid=forIn (m:=Id) [1:1025] #[one] (fun j a => .yield (decayStep base j a)) := rfl
  have h : P 1025 decayGrid := by
    rw [rep,Std.Legacy.Range.forIn_eq_forIn_range']; exact I.nat_range_invariant P _ step 1 1024 _ init
  exact ⟨h.2.1,fun j hj => h.2.2 j (by omega)⟩

theorem printed_base_densities (j : ℕ) (jp : 0<j) (hj : j≤1024) :
    let u := decayGrid[j]!
    let t := (j:ℝ)/16
    (divPos (scale u 4) (mul (rat j 16) (sub one (mul u u)))).Contains (density 0 t) ∧
    (divPos (scale u 4) (add one (mul u u))).Contains (density 1 t) := by
  let t := (j:ℝ)/16
  let u := Real.exp (-Real.pi*t)
  have tp : 0<t := by dsimp [t]; positivity
  have hv := printed_decay.2 j hj
  have fq : (rat j 16).Contains t := by simpa [t] using I.contains_rat j 16 (by decide)
  have oneI : one.Contains 1 := by simpa [one] using I.contains_whole 1
  have gd : meshGuard j=true := by
    simpa only [show j-1+1=j by omega] using List.all_eq_true.mp printed_mesh_guards.2 (j-1) (List.mem_range.mpr (by omega))
  obtain ⟨ga,gb⟩ := Bool.and_eq_true_iff.mp gd
  have hu : (scale decayGrid[j]! 4).Contains (u*4) := I.contains_scale hv 4
  have sq : (mul decayGrid[j]! decayGrid[j]!).Contains (u*u) := I.contains_mul hv hv
  have ac := I.contains_divPos hu (I.contains_mul fq (I.contains_sub oneI sq)) (I.valid_divisors ga).2
  have bc := I.contains_divPos hu (I.contains_add oneI sq) (I.valid_divisors gb).2
  have ep := Real.exp_pos (Real.pi*t)
  have ee := Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos tp)
  have e2 : Real.exp (Real.pi*t)^2≠1 := by nlinarith only [ee,mul_pos (sub_pos.mpr ee) (add_pos ep (by norm_num : (0:ℝ)<1))]
  constructor
  · convert ac using 1
    rw [density_zero tp,Real.sinh_eq]
    dsimp only [u]; rw [neg_mul,Real.exp_neg]; field_simp [ep.ne',tp.ne',e2] <;> ring
  · convert bc using 1
    rw [density_one,Real.cosh_eq]
    dsimp only [u]; rw [neg_mul,Real.exp_neg]; field_simp [ep.ne'] <;> ring

end SPA
