module
public import Unified.QuotientModel
import all Unified.QuotientModel
@[expose] public section


/-!
A derivative-free local optimality proof. The non-site part of G is concave in the
intensity, since it is an infimum of affine functions. At the product law built from
the output the minimizing sequence is known. Its value combines with the site tangent
to give a finite-step estimate by the *unrelaxed* cost at the starting law.
-/
noncomputable section
namespace Unified.Quotient
open Set Filter Topology

variable {d : ℕ} {r S T t : ℝ} {w v z x : Seq}

def Mix (w v z : Seq) (t : ℝ) : Prop := ∀ n, z n = (1 - t) * w n + t * v n

/-- Concavity of G minus the site cost, proved term by term. -/
theorem concave_part (hd : 0 < d) (hr : 0 < r)
    (hw : Regular w) (hv : Regular v) (hz : Regular z)
    (hm : Mix w v z t) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * G d r 0 w + t * G d r 0 v ≤ G d r 0 z := by
  let f (u : Seq) := Jterm d r u (best d r ∘ u)
  have hc (hu : Regular w) (n : ℕ) :
      f w n ≤ Jterm d r w (best d r ∘ z) n := by
    unfold f Jterm
    simp only [Function.comp_apply, cost_best hd hr (hu.nn n)]
    exact div_le_div_of_nonneg_right
      (coordinate hd hr (hu.nn n) (best_nonneg d hr (hz.nn n))).1 (den_pos n).le
  have hc' (n : ℕ) : f v n ≤ Jterm d r v (best d r ∘ z) n := by
    unfold f Jterm
    simp only [Function.comp_apply, cost_best hd hr (hv.nn n)]
    exact div_le_div_of_nonneg_right
      (coordinate hd hr (hv.nn n) (best_nonneg d hr (hz.nn n))).1 (den_pos n).le
  have hpt (n : ℕ) : (1 - t) * f w n + t * f v n ≤ f z n := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hc hw n) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hc' n) ht.1)) ?_
    unfold f Jterm cost
    simp only [Function.comp_apply, hm n]
    exact le_of_eq (by ring)
  have hs₁ := (regular_best_series hd hr hw).mul_left (1 - t)
  have hs₂ := (regular_best_series hd hr hv).mul_left t
  have ho := (hs₁.add hs₂).tsum_le_tsum hpt (regular_best_series hd hr hz)
  rw [hs₁.tsum_add hs₂, tsum_mul_left, tsum_mul_left] at ho
  rw [attained hd hr hw, attained hd hr hv, attained hd hr hz]
  simpa only [J, zero_add] using ho

/-- Any step towards the product law improves the relaxed score by at least
the step size times the suboptimality of the trial coordinates. -/
theorem finite_step (hd : 0 < d) (hr : 0 < r)
    (hw : Regular w) (hv : Regular v) (hz : Regular z) (hx : Regular x)
    (hprod : v = mass d r ∘ x) (hm : Mix w v z t) (ht : t ∈ Icc (0 : ℝ) 1)
    (hsite : S + 2 * (∑' n, Dterm w z x n) ≤ T) :
    (1 - t) * G d r S w + t * J d r S w x ≤ G d r T z := by
  have hscale : (∑' n, Dterm w z x n) = t * ∑' n, Dterm w v x n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [Dterm, Dterm, hm n]
    ring
  have hb : best d r ∘ v = x := by
    rw [hprod]
    funext n
    exact best_mass hd hr (hx.nn n)
  have hv0 : G d r 0 v = Gamma d r 0 x := by
    rw [attained hd hr hv, hb, expand_J d r _ hv hv hx hprod]
    simp [Dterm]
  have hc := concave_part hd hr hw hv hz hm ht
  rw [hv0] at hc
  rw [hscale] at hsite
  rw [expand_J d r _ hw hv hx hprod]
  unfold G score Gamma at *
  linarith only [hc, hsite]

namespace Model
variable {Ω Ξ : Type*} (M : Model d r Ω Ξ)

/-- A single non-improving step suffices, without any differentiation. -/
theorem one_step {u z : Ω} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hm : Mix (M.W u) (M.W (M.prod (M.output u))) (M.W z) t)
    (hsite : M.site u + 2 * (∑' n, Dterm (M.W u) (M.W z) (M.X (M.output u)) n) ≤ M.site z)
    (hle : M.relaxed z ≤ M.relaxed u) : u = M.prod (M.output u) := by
  have hf := finite_step M.hd M.hr (M.regW u) (M.regW _) (M.regW z) (M.regX _)
    (M.product (M.output u)) hm ⟨ht.1.le, ht.2⟩ hsite
  have ho := optimize M.hd M.hr (M.regW u) (M.regX (M.output u)).nn
    ((M.regW u).J_sm (M.regX (M.output u)) d r) (M.site u)
  apply (M.coordinate_iff u _).mp
  apply ho.2.mp
  refine le_antisymm ho.1 (le_of_mul_le_mul_left ?_ ht.1)
  unfold relaxed at hle
  linarith only [hf, hle]

/-- Local part of Proposition 2.1, assuming the ordinary mixture-moment rule
and tangent just along the segment towards the proposed update. -/
theorem local_minimizing {u : Ω} (hs : 0 < M.site u) (hr : r = M.R u)
    (path : ℝ → Ω)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1,
      Mix (M.W u) (M.W (M.prod (M.output u))) (M.W (path t)) t)
    (hsite : ∀ t ∈ Ioo (0 : ℝ) 1,
      M.site u + 2 * (∑' n, Dterm (M.W u) (M.W (path t)) (M.X (M.output u)) n) ≤ M.site (path t))
    (hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < M.site (path t) → M.R u ≤ M.R (path t)) :
    u = M.prod (M.output u) ∧ M.update (M.output u) = M.output u ∧
    M.trial (M.output u) = 0 := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, h⟩ := (he.and hmin).exists
  have hz : M.relaxed u = 0 :=
    (crossing M.hd M.hr hs ((M.regW u).B_nn d)).2.2.mpr hr
  have hz' : M.relaxed (path t) ≤ M.relaxed u := by
    rw [hz]
    rcases lt_or_ge 0 (M.site (path t)) with p | p
    · exact (crossing M.hd M.hr p ((M.regW _).B_nn d)).2.1.mpr (hr.le.trans (h p))
    · have hp : 0 ≤ coeff d r :=
        mul_nonneg (scale_pos M.hd).le (Real.rpow_nonneg M.hr.le _)
      exact sub_nonpos.mpr (p.trans (mul_nonneg hp ((M.regW _).B_nn d)))
  have eq := M.one_step ⟨ht.1, ht.2.le⟩ (hm t ht) (hsite t ht) hz'
  exact ⟨eq, congrArg M.output eq.symm, ((M.improve u).2.mpr eq).symm.trans hz⟩

end Model
end Unified.Quotient
