module
public import Unified.MellinDiagonal
import all Unified.MellinDiagonal
@[expose] public section


/-! The diagonal of the projected scalar kernel is strictly positive in
the interior. Thus inversion implies its own diagonal integrability. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause Function
variable {d : ℕ} {ρ : ProbabilityMeasure UnitI} {r : ℝ}

theorem both_origin (p q : Square) : both p (both q site) 0 =
    1/2 * bracket (1 - (p.1:ℝ)*q.1) (1 - (p.2:ℝ)*q.2) := by
  simp [both,merge,site,Z,pri,post,glue_zero,glue,flipPair,flipUnit,pairProduct,bracket,
    mul_comm]
  ring

theorem both_project (p q : Square) (f : Pair → ℝ) (z : Pair) :
    both p (project q f) z = center (fun y => both p (both y f) z) q := by
  simp only [both,project,center]
  ring

theorem project_origin (p : Square) : project p (project p site) 0 =
    ((1-(p.2:ℝ)*p.2) * Real.log (1-(p.2:ℝ)*p.2) -
     2*(p.2:ℝ)*(1-(p.2:ℝ))*Real.log (1-(p.2:ℝ))) / (1-(p.1:ℝ)*p.1) / 2 := by
  rw [project]
  simp only [both_project,both_origin,center,bracket]
  simp
  ring

theorem entropy_tangent {x : ℝ} (hx : 0 < x) (h : x ≠ 1) :
    x-1 < x * Real.log x := by
  have t := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) (by simpa using h)) hx
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hx.ne'] at t
  linarith

theorem project_origin_pos (p : Square) (hp : (p.1:ℝ)<1) (a : 0 < (p.2:ℝ))
    (b : (p.2:ℝ) < 1) : 0 < project p (project p site) 0 := by
  rw [project_origin]
  have h : (p.1:ℝ)*p.1 < 1 :=
    (mul_le_of_le_one_right p.1.property.1 hp.le).trans_lt hp
  refine div_pos (div_pos ?_ (sub_pos.mpr h)) (by norm_num)
  have e := sub_pos.mpr b
  have t : 0 < 1+(p.2:ℝ) := by linarith
  rw [show 1-(p.2:ℝ)*p.2 = (1-p.2)*(1+(p.2:ℝ)) by ring,
    Real.log_mul e.ne' t.ne']
  have s := entropy_tangent e (by linarith)
  have u := entropy_tangent t (by linarith)
  have v := mul_pos e (show 0 < (1-(p.2:ℝ))*Real.log (1-(p.2:ℝ)) +
      (1+(p.2:ℝ))*Real.log (1+(p.2:ℝ)) by linarith)
  convert v using 1
  ring

namespace Spectrum
variable (S : Spectrum)

def Deterministic : Prop :=
  ∀ z, Safe z → ∀ p q : Square, (p.1:ℝ) < 1 → (q.1:ℝ) < 1 →
    project q (project p site) z = ∫ x, S.scalar z p q x ∂S.μ

theorem scalar_of_identity (H : S.Deterministic) : S.ScalarInversion := by
  refine ⟨H,fun p hp => ?_⟩
  rcases p.2.property.1.eq_or_lt with a|a
  · have e : p.2 = 0 := Subtype.ext a.symm
    have g : p = (p.1,0) := Prod.ext rfl e
    rw [g]
    simp [amplitude,coeff,center]
  rcases p.2.property.2.eq_or_lt with b|b
  · have e : p.2 = 1 := Subtype.ext b
    have g : p = (p.1,1) := Prod.ext rfl e
    rw [g]
    simp [amplitude,coeff,center]
  have t := project_origin_pos p hp a b
  rw [H 0 safe_zero p p hp hp] at t
  simp only [scalar,w,wave_zero,one_mul,← sq] at t
  exact Integrable.of_integral_ne_zero t.ne'

def fromIdentity (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (H : S.Deterministic) : TreeData ρ d r :=
  S.scalarTree hd hr F (S.scalar_of_identity H)

theorem identity_maximum (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (H : S.Deterministic) :
    ∃ Q ∈ admissible ρ, treeUpdate d r Q = Q ∧
      ∀ R ∈ admissible ρ, poissonScore d r R ≤ poissonScore d r Q :=
  (S.fromIdentity hd hr F H).maximum
end Spectrum
end Stationarity.PoissonMix
