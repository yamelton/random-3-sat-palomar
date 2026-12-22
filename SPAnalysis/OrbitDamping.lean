module
public import SPAnalysis.OrbitGridArith
import all SPAnalysis.OrbitGridArith
public import SPAnalysis.OrbitLinearization
import all SPAnalysis.OrbitLinearization
public import GlobalAudit.Orbit
import all GlobalAudit.Orbit
@[expose] public section


noncomputable section
namespace SPA.Global
open Grid

/-- The rounded record encloses the actual damping and the error after
subtracting its common-head and common-density linear terms. -/
theorem orbit_damping_sound (X : Grid) (H O Q U : ℤ) (hH : 0≤H) (hO : 0≤O) (hQ : 0≤Q) (hU : 0≤U)
    {c h o u : ℝ} (center : X.Contains c) (head : |h|≤value H) (other : |o|≤value O) (density : |u|≤value U)
    (law : |c+h+o|≤2) (neg : (value Q+u)*(c+h+o)≤0) :
    let f := orbitDamping X H O Q U
    let z := Real.exp ((value Q+u)*(c+h+o))
    z≤value f.top ∧ |z-(value f.center+value f.linear*value Q*h+u*value f.density)|≤value f.error := by
  let mag := H+O
  let b := grTimesNonneg X Q
  let R := upProduct Q mag+upProduct U (min (2*gridOne) (grAbs X+mag))
  let total := gridDamp ⟨b.lo-R,b.hi+R⟩
  let val := gridDamp b
  let p := grMid val
  let t := value Q*c
  let z := (value Q+u)*(c+h+o)
  have B : b.Contains t := by simpa only [b,t,mul_comm c (value Q)] using scale_contains center hQ
  have Hmag : |h+o|≤value mag := (abs_add_le _ _).trans (by simpa [mag] using add_le_add head other)
  have Xmag : |c+h+o|≤value (min (2*gridOne) (grAbs X+mag)) := by
    rw [value_min]; apply le_min
    · norm_num [two_mul,value_add]; exact law
    · rw [add_assoc]; exact (abs_add_le _ _).trans (by simpa using add_le_add (abs_le_grid center) Hmag)
  have rad : |z-t|≤value R := by
    have idz : z-t=value Q*(h+o)+u*(c+h+o) := by dsimp only [z,t]; ring
    rw [idz]; apply (abs_add_le _ _).trans
    simp only [R,value_add,abs_mul,abs_of_nonneg (value_nonneg hQ)]
    exact add_le_add ((mul_le_mul_of_nonneg_left Hmag (value_nonneg hQ)).trans (le_up _ _))
      ((mul_le_mul density Xmag (abs_nonneg _) (value_nonneg hU)).trans (le_up _ _))
  have W := abs_le.mp rad
  have raw : (⟨b.lo-R,b.hi+R⟩ : Grid).Contains z := by
    change value (b.lo-R)≤z ∧ z≤value (b.hi+R)
    change value b.lo≤t ∧ t≤value b.hi at B
    rw [value_sub b.lo R,value_add b.hi R]; constructor <;> linarith only [B.1,B.2,W.1,W.2]
  have cap := gridDamp_contains raw neg
  change value total.lo≤Real.exp z ∧ Real.exp z≤value total.hi at cap
  have eqn : orbitDamping X H O Q U=if b.hi≤0 ∧ R*5<2*gridOne then
      ⟨p,p,grMid (grTimesNonneg X p),upProduct (grRadius val) (gridOne+R)+
       ceilShift (upProduct total.hi (upProduct R R)) 1+
       upProduct p (upProduct Q O+upProduct U mag)+upProduct U (grRadius (grTimesNonneg X p)),total.hi⟩
      else ⟨p,0,0,max (p-total.lo) (total.hi-p),total.hi⟩ := by
    unfold orbitDamping
    dsimp only
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rfl
  dsimp only
  rw [eqn]
  split
  · rename_i choose
    refine ⟨cap.2,?_⟩
    have tneg := B.2.trans ((value_mono choose.1).trans_eq value_zero)
    have vb := gridDamp_contains B tneg
    have p0 : 0≤p := mid_nonneg vb (exp_lo_nonneg b.lo)
    let den := grTimesNonneg X p
    have denBox : den.Contains (c*value p) := scale_contains center p0
    have mixed : |value Q*o+u*(h+o)|≤value (upProduct Q O+upProduct U mag) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (value_nonneg hQ),value_add]
      exact add_le_add ((mul_le_mul_of_nonneg_left other (value_nonneg hQ)).trans (le_up _ _))
        ((mul_le_mul density Hmag (abs_nonneg _) (value_nonneg hU)).trans (le_up _ _))
    have R0 := (abs_nonneg _).trans rad
    have Bt : (⟨b.lo-R,b.hi+R⟩ : Grid).Contains t := by
      change value (b.lo-R)≤t ∧ t≤value (b.hi+R)
      change value b.lo≤t ∧ t≤value b.hi at B
      rw [value_sub b.lo R,value_add b.hi R]; constructor <;> linarith only [B.1,B.2,R0]
    have T := (gridDamp_contains Bt tneg).2
    have Ht := damping_linearization (b:=t) (z:=z) (p:=value p) (P:=value (grMid den)) (K:=value total.hi)
      rfl rfl (value_nonneg p0) density rad T cap.2 (midpoint_error vb) mixed (midpoint_error denBox)
    have E1 : value (grRadius val)*(1+value R)≤value (upProduct (grRadius val) (gridOne+R)) := by
      simpa using le_up (grRadius val) (gridOne+R)
    have E2 : value total.hi*(value R)^2/2≤value (ceilShift (upProduct total.hi (upProduct R R)) 1) := by
      apply le_trans _ (half_up _)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [sq]
      exact (mul_le_mul_of_nonneg_left (le_up R R) ((Real.exp_nonneg _).trans cap.2)).trans (le_up _ _)
    have E3 := le_up p (upProduct Q O+upProduct U mag)
    have E4 := le_up U (grRadius den)
    change _≤value (((_+_)+_)+_)
    simp only [value_add]
    apply Ht.trans
    simpa only [value_add] using! add_le_add (add_le_add (add_le_add E1 E2) E3) E4
  · exact ⟨cap.2,by
      change |Real.exp z-(value p+value 0*value Q*h+u*value 0)|≤value (max (p-total.lo) (total.hi-p))
      simp only [value_zero,zero_mul,mul_zero,add_zero,value_max,value_sub,abs_le]
      have L := le_max_left (value p-value total.lo) (value total.hi-value p)
      have H' := le_max_right (value p-value total.lo) (value total.hi-value p)
      constructor <;> linarith only [cap.1,cap.2,L,H']⟩

end SPA.Global
