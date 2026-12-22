module
public import BypassFinite.Root
import all BypassFinite.Root
@[expose] public section


/-! The two scalar majorants are transferred to an arbitrary calibrated
warning law. All dependence on the height grid enters through Scalar. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open ThreeSat.Tree (Process)
open ThreeSat.Thin ThreeSat.Coordinate ThreeSat.Polarized
noncomputable section

namespace BypassFinite

def gain (z : ℝ) : ℝ := z^3 / (1 + z^3)
def benefitRatio (z : ℝ) : ℝ := 3*z^4 / (1 + z^2 + z^4)
def Plan.block (d : Plan) (v : ℝ) : ℝ := ∑ k ∈ range d.N, d.p k * (1-v^(2^k))

def Plan.Scalar (d : Plan) (R D A : ℝ) : Prop :=
  ∀ z ∈ Icc (0:ℝ) 1, gain z - R*benefitRatio z ≤ A ∧
    gain z - R*benefitRatio z ≤ D + d.block (1-z^6)

theorem ratios (p : Point) :
    ∃ z ∈ Icc (0:ℝ) 1, X p = 1-z^6 ∧
      soft p = X p * gain z * rootWeight p ∧
      pointH p = X p * benefitRatio z * rootWeight p := by
  let z := post p ^ ((1:ℝ)/6)
  have hv := post_ok p
  have hz : z ∈ Icc (0:ℝ) 1 :=
    ⟨rpow_nonneg hv.1 _, rpow_le_one hv.1 hv.2 (by norm_num)⟩
  have h₃ : z^3 = √(post p) := by
    rw [sqrt_eq_rpow,show z=post p^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]
    norm_num
  have h₄ : z^4 = post p^ζ := by
    rw [ζ,show z=post p^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]
    norm_num
  have h₆ : z^6 = post p := by
    rw [show z=post p^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]
    norm_num
  have hx : X p = 1-z^6 := by rw [h₆,post]; ring
  refine ⟨z,hz,hx,?_,?_⟩
  · change (√(post p)-post p)*rootWeight p = _
    rw [← h₃,← h₆,hx,gain]
    have hn := hz.1
    field_simp
    ring
  · rw [pointH,benefit,← h₄,← h₆,hx,benefitRatio]
    field_simp
    ring

theorem block_mean (d : Plan) (hj : d.J = 6) (hq : d.q = qc) (W : Experiment) :
    Mean W.law (fun p => X p * poly (x p) * d.block (X p)) (d.linear W) := by
  have hx (k j : ℕ) : Mean W.law
      (fun p => d.p k * qc j * (X p * (1-X p^(2^k)) * x p^j))
      (d.p k * qc j * W.deficit (2^k-1) j) := by
    rw [Experiment.deficit]
    refine (((W.c_mean 1 j).sub (W.c_mean (2^k-1+2) j)).scale (d.p k * qc j)).congr ?_
    intro p
    have e : 2^k-1+2 = 2^k+1 := by
      have : 0 < (2:ℕ)^k := by positivity
      omega
    rw [Info.mixed,Info.mixed,e,pow_succ]
    ring
  rw [Plan.linear,hj,hq]
  refine (Mean.finite_sum (range d.N) (fun k _ => Mean.finite_sum (range 6)
    (fun j _ => hx k j))).congr ?_
  intro p
  rw [Plan.block,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← poly_sum,mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem height_point {d : Plan} {R D A : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ A)
    (hc : d.Scalar R D A) (p : Point) :
    soft p ≤ R * pointH p + D * (X p * rootWeight p) +
      A * (231/1024 * tail p) + X p * poly (x p) * d.block (X p) := by
  obtain ⟨z,hz,hx,hs,hh⟩ := ratios p
  obtain ⟨hu,hv⟩ := hc z hz
  rw [← hx] at hv
  obtain ⟨hl,hr⟩ := root_sandwich p
  have hX := (Xr p).1
  have h₁ := mul_le_mul_of_nonneg_right hu (mul_nonneg hX hl)
  have h₂ := mul_le_mul_of_nonneg_right hv (mul_nonneg hX (poly_nn (xr p).1))
  have h₃ := mul_le_mul_of_nonneg_left hr (mul_nonneg ha hX)
  have h₄ := mul_nonneg hd (mul_nonneg hX hl)
  rw [hs,hh,tail]
  linarith only [h₁,h₂,h₃,h₄]

theorem reach {d : Plan} (hj : d.J = 6) (hq : d.q = qc)
    {R D A f : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ D) (ha : 0 ≤ A)
    (hf : R*(21/1000) + D*(29/100) + A*(21/1000) ≤ f)
    (hc : d.Scalar R D A) : d.Reach f := by
  intro P inst E hp h hiw hH
  have hcal : E.warning.Calibrated := h.power 1
  have he := ((((meanH E.warning).scale R).add ((root_mass_mean hcal).scale D)).add
    (((tail_mean hcal).scale (231/1024)).scale A)).add (block_mean d hj hq E.warning)
  refine ((soft_mean E.warning).mono he (height_point hd ha hc)).trans ?_
  have hm := BypassNext.warning_mass hp hiw
  have ht := tail_cap hp h hiw
  linarith only [hf,mul_le_mul_of_nonneg_left hH hr,mul_le_mul_of_nonneg_left hm hd,
    mul_le_mul_of_nonneg_left ht ha]

#print axioms reach

end BypassFinite
