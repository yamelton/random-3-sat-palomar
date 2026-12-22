module
public import Direct.RationalClause
import all Direct.RationalClause
public import Direct.RationalSite
import all Direct.RationalSite
@[expose] public section


/-! An accepted certificate excludes even equality with the threshold.
Interpolation is used only for a finite law, followed by continuity. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.RationalTest

open ThreeSat.Upper (moments row response signMoment gapMoment signedChoose Trial)
open OAI.FixedClauseThreshold (limitingCenter)
open Random3SAT.Direct

variable {G : Grid} {c : ℚ}
open ThreeSat.Upper (star coeff_limit)

theorem sub_bound (hv : G.valid) {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < limitingCenter 3) (H : ℕ) :
    (∑ j ∈ range H, response r G.M (j+1)^2 / (j+1)) ≤ 2*r*(∑' j, G.entry j) := by
  have ht : Tendsto (fun k : ℕ => star k r H (gapMoment G.M)) atTop
      (𝓝 (∑ j ∈ range H, response r G.M (j+1)^2 / (j+1))) := by
    simp_rw [ThreeSat.Upper.star_expansion]
    apply tendsto_finset_sum
    intro j _
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
      (coeff_limit j).mul_const (response r G.M (j+1)^2)
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro k
  have hu := ThreeSat.Upper.dominated_trial (G.data hv)
    (r:=⟨r,hr⟩) hlt (Nat.cast_nonneg k) H G.M (fun j => (congrFun (G.moments_eq hv) j).le)
    (G.entry_sum hv).hasSum
  rw [G.moments_eq hv] at hu
  exact hu

theorem at_most (hv : G.valid) {r : ℝ} (hr : 0 ≤ r)
    (hle : r ≤ limitingCenter 3) (H : ℕ) :
    siteSum r H G.M ≤ 2*r*(∑' j, G.entry j) := by
  let R := limitingCenter 3
  let T (d : ℝ) := ∑ j ∈ range H, response d G.M (j+1)^2 / (j+1)
  have hc : Continuous T := by
    unfold T response row signMoment
    fun_prop
  have hs : IsClosed {d | T d ≤ 2*d*(∑' j, G.entry j)} := isClosed_le hc (by fun_prop)
  have he : Ico (0:ℝ) R ⊆ {d | T d ≤ 2*d*(∑' j, G.entry j)} :=
    fun d hd => sub_bound hv hd.1 hd.2 H
  have hu := closure_minimal he hs
  rw [closure_Ico ThreeSat.limit_isThreshold.1.ne] at hu
  refine le_trans ?_ (show T r ≤ _ from hu ⟨hr,hle⟩)
  apply sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total (response r G.M (j+1)) 0 with h|h
  · rw [max_eq_left h, zero_pow (by decide : 2 ≠ (0:ℕ))]
    exact sq_nonneg _
  rw [max_eq_right h]

theorem sound {w : Certificate} (h : check c w = true) : limitingCenter 3 < (c:ℝ) := by
  obtain ⟨hp,hv,ht⟩ := of_decide_eq_true h
  by_contra! hle
  have hp' : (0:ℝ) < c := by exact_mod_cast hp
  have hh : 2*(c:ℝ)*(w.grid.clause w.J : ℝ) < (w.grid.site c w.H w.n : ℝ) :=
    by exact_mod_cast ht
  exact hh.not_ge ((w.grid.site_bound hv hp.le w.H w.n).trans
    ((at_most hv hp'.le hle w.H).trans
      (mul_le_mul_of_nonneg_left (w.grid.clause_bound hv w.J) (by positivity))))

end Random3SAT.RationalTest
