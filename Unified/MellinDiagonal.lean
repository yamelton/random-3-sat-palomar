module
public import Unified.MellinScalar
import all Unified.MellinScalar
@[expose] public section


/-! No absolute integral estimate needs to be assumed for nonempty
backgrounds. The diagonal at the empty background suffices. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause Function
variable {Q R : Law} {d : ℕ} {ρ : ProbabilityMeasure UnitI} {r : ℝ} {f : Pair → ℝ} {K : ℝ}

theorem project_bound (hK : 0 ≤ K) (h : ∀ z, |f z| ≤ K * gauge z)
    (p : Square) (z : Pair) : |project p f z| ≤ 4*K * W 0 * W p * gauge z := by
  let c := K * W 0 * W p * gauge z
  have b (y : UnitI) : |both (p.1,y) f z| ≤ c := by
    have e (u : Pair) (hu : gauge u = W 0 * W p) : |f (merge u z)| ≤ c := by
      refine (h _).trans ((mul_le_mul_of_nonneg_left (gauge_merge u z) hK).trans_eq ?_)
      rw [hu]
      unfold c
      ring
    have a := e ((p.1,y),0) (mul_comm (W p) _)
    have t := e (0,(p.1,y)) rfl
    rw [both,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    linarith
  have bp : |both p f z| ≤ c := b p.2
  have e : 4*K * W 0 * W p * gauge z = c + (c + (c+c)) := by unfold c; ring
  rw [e,project,center]
  refine (abs_sub _ _).trans (add_le_add bp ((abs_add_le _ _).trans (add_le_add (b 0) ?_)))
  rw [abs_mul,abs_of_nonneg p.2.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) p.2.property.2).trans
    ((abs_sub _ _).trans (add_le_add (b 1) (b 0)))

theorem site_diagonal : ∃ C : ℝ, ∀ p : Square, project p (project p site) 0 ≤ C * (W p)^2 := by
  obtain ⟨K,hK,k⟩ := site_controlled.bound
  refine ⟨16*K * W 0 ^ 2 * gauge 0,fun p => ?_⟩
  have h := project_bound
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hK) (W_pos _).le) (W_pos p).le)
    (project_bound hK k p) p 0
  exact (le_abs_self _).trans (h.trans_eq (by ring))

namespace Spectrum
variable (S : Spectrum)

/-- Only deterministic scalar inversion and integrability of its diagonal.
The scalar products are projected in both posterior coordinates. -/
structure ScalarInversion : Prop where
  identity : ∀ z, Safe z → ∀ p q : Square, (p.1:ℝ) < 1 → (q.1:ℝ) < 1 →
    project q (project p site) z = ∫ x, S.scalar z p q x ∂S.μ
  diagonal : ∀ p : Square, (p.1:ℝ) < 1 → Integrable (fun x => S.amplitude p x ^ 2) S.μ

def power (p : Square) (x : S.Ω) := (S.amplitude p x / W p)^2

theorem scalar_le (z : Pair) (p q : Square) (x : S.Ω) :
    ‖S.scalar z p q x‖ ≤ (gauge z * (W p * W q)) * (S.power p x + S.power q x) := by
  have e (a b : ℝ) : |a| * |b| ≤ a^2 + b^2 := by
    nlinarith [sq_nonneg (|a| - |b|),sq_abs a,sq_abs b,sq_nonneg a,sq_nonneg b]
  have h := mul_le_mul_of_nonneg_left (e (S.amplitude p x / W p) (S.amplitude q x / W q))
    (mul_nonneg (gauge_pos z).le (mul_nonneg (W_pos p).le (W_pos q).le))
  rw [Real.norm_eq_abs,scalar,mul_assoc,abs_mul]
  refine (mul_le_mul_of_nonneg_right ((S.band x).wave_le z) (abs_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) h
  rw [abs_mul,abs_div,abs_div,abs_of_pos (W_pos p),abs_of_pos (W_pos q)]
  have hp := W_pos p
  have hq := W_pos q
  field_simp

theorem projected_of_scalar (H : S.ScalarInversion) : S.ProjectedInversion := by
  intro z hz
  obtain ⟨C,c⟩ := site_diagonal
  have a (p : Square) (hp : (p.1:ℝ) < 1) :
      Integrable (S.power p) S.μ ∧ (∫ x, S.power p x ∂S.μ) ≤ C := by
    have e := H.identity 0 safe_zero p p hp hp
    simp only [scalar,w,wave_zero,one_mul,← sq] at e
    unfold power
    simp only [div_pow]
    refine ⟨(H.diagonal p hp).div_const _,?_⟩
    rw [integral_div,← e]
    exact (div_le_iff₀ (sq_pos_of_pos (W_pos p))).mpr (c p)
  refine ⟨S.scalar_m z,H.identity z hz,gauge z * (C + C),fun p q hp hq => ?_⟩
  obtain ⟨pi,pe⟩ := a p hp
  obtain ⟨qi,qe⟩ := a q hq
  have i := (pi.add qi).const_mul (gauge z * (W p * W q))
  have m : Measurable (S.scalar z p q) := by
    have m := (S.scalar_m z).comp
      (show Measurable (fun x : S.Ω => ((p,q),x)) by fun_prop)
    exact m
  have j := i.mono' m.aestronglyMeasurable (Eventually.of_forall (S.scalar_le z p q))
  refine ⟨j,(integral_mono j.norm i (S.scalar_le z p q)).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add pi qi]
  rw [mul_right_comm (gauge z) (C+C)]
  exact mul_le_mul_of_nonneg_left (add_le_add pe qe)
    (mul_nonneg (gauge_pos _).le (mul_nonneg (W_pos _).le (W_pos _).le))

def scalarTree (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (H : S.ScalarInversion) : TreeData ρ d r :=
  S.tree hd hr F (S.local_of_projected F (S.projected_of_scalar H))

theorem scalar_maximum (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (H : S.ScalarInversion) :
    ∃ Q ∈ admissible ρ, treeUpdate d r Q = Q ∧
      ∀ R ∈ admissible ρ, poissonScore d r R ≤ poissonScore d r Q :=
  (S.scalarTree hd hr F H).maximum
end Spectrum
end Stationarity.PoissonMix
