module
public import TrackStairGrid.Total
import all TrackStairGrid.Total
@[expose] public section


/-!
For each selected positive front frequency, only an even prefix of rear
frequencies is evaluated. We first keep the full rear table in the Cartesian
mesh estimate. Each omitted pair is paid for by the corresponding product
majorant. The total charge then depends just on the retained products.
-/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace TrackStairGrid

open ThreeSat ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal
open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights
open ThreeSat.Mesh ThreeSat.Midpoint

variable {A B : Chart} {i n : ℕ} {m : ℕ → ℕ} {G : Densities} {k : ℤ}

theorem prefix_ok (hc : covers A B n m k = true) (hi : i < n) :
    m i ≤ B.size ∧ m i % 2 = 0 := by
  have he := (of_decide_eq_true hc).2.1
  simp only [rangeAll,List.all_eq_true,List.mem_range,decide_eq_true_eq] at he
  exact he i hi

/-- Upper mass of the selected rear prefix in a row. -/
def rearMass (B : Chart) (q : ℕ) :=
  ∑ p ∈ simple B q, capT 14 (fun _ => 1) p

/-- Total mass of the product majorant over the selected mesh. -/
def retained (A B : Chart) (n : ℕ) (m : ℕ → ℕ) :=
  ∑ i ∈ range n, (capS 14 rowCap (pick A i) + capS 14 rowCap (reflect (pick A i))) *
    rearMass B (m i)

theorem covered (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hc : covers A B n m k = true) :
    83535026125/10^9 + 1/10^9 - (k:ℝ)/10^12 ≤ retained A B n m := by
  obtain ⟨hn,_,he⟩ := of_decide_eq_true hc
  have hh : (83535026125*1000+1000-(k:ℝ))*(D:ℝ)^2 ≤
      10^12*(∑ i ∈ range n, (lower true (pick A i):ℝ) * subtotal false B (m i)) := by
    unfold Midpoint.base at he
    rw [Radar.total_eq] at he
    exact_mod_cast he
  have hu : (∑ i ∈ range n, (lower true (pick A i):ℝ) * subtotal false B (m i))
      ≤ retained A B n m * (D:ℝ)^2 := by
    rw [retained,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hm := (prefix_ok hc (mem_range.mp hi)).1
    have h₁ := Midpoint.left_ok hg ha ((mem_range.mp hi).trans_le hn)
    have h₂ : (subtotal false B (m i):ℝ) ≤ rearMass B (m i) * (D:ℝ) := by
      rw [subtotal,Radar.total_eq,Int.cast_sum,rearMass,plain hb hm,sum_mul]
      exact sum_le_sum fun j hj => Midpoint.right_ok hg hb ((mem_range.mp hj).trans_le hm)
    have hn' : 0 ≤ (lower true (pick A i):ℝ) := by
      exact_mod_cast (le_max_left 0 _ : 0 ≤ lower true (pick A i))
    apply (mul_le_mul h₁ h₂ (subtotal_nn _ _ _) (hn'.trans h₁)).trans_eq
    ring
  apply le_of_mul_le_mul_right _ (pow_pos dpos 2)
  linarith only [hu,hh]

def rowSum (G : Densities) (F : Node → ℝ) (p : Pick) (B : Chart) (q : ℕ) :=
  ∑ y ∈ simple B q, Mesh.s G 14 p * Mesh.t G 14 y * F (rowS 14 p,rowT 14 y)

/-- Every term of the product majorant less the actual sample is nonnegative.
    Restricting its sum to the retained prefix therefore gives a lower bound. -/
theorem restrict_row (hg : Canonical G) {F : Node → ℝ}
    (hu : Cover G 14 F (rightCap (fun _ => 1)) rowCap (fun _ => 1) capMass 1)
    (p : Pick) {q : ℕ} (hq : q ≤ B.size) :
    capS 14 rowCap p * rearMass B q - rowSum G F p B q ≤
      capS 14 rowCap p * rearMass B B.size - rowSum G F p B B.size := by
  unfold rearMass rowSum
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum_of_subset_of_nonneg (image_mono _ (range_mono hq)) ?_
  intro y _ _
  have ht : capT 14 (fun _ => 1) y = Mesh.t G 14 y := by
    simp only [capT,Mesh.t,weightAt,blanket,id_eq,one_mul,hg.rows]
  have hw : Mesh.s G 14 p * F (rowS 14 p,rowT 14 y) ≤ capS 14 rowCap p := by
    simpa only [rightCap,mul_one] using hu.major p (rowT 14 y)
  rw [ht,sub_nonneg,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hw (t_nn 14 (by norm_num) _ _)

/-- Pairing opposite frequencies is local to each row. -/
theorem row_pair (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hi : i < A.size) {q : ℕ} (hq : q ≤ B.size) (he : q % 2 = 0)
    (E F : Experiment) (r : ℝ≥0) :
    rowSum G (liftAt E.warning F.warning r) (pick A i) B q +
      rowSum G (liftAt E.warning F.warning r) (reflect (pick A i)) B q ≤
      ∑ j ∈ range q, sampleGap A B E F r i j := by
  unfold rowSum
  rw [plain hb hq,fold_second hb hq he,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [flip_gap,← add_mul]
  have hw := paid_pair hg ha hb hi ((mem_range.mp hj).trans_le hq)
  simp only [sampleGap,rowLevel,colS,colT,show (D0:ℝ)=14 by norm_num [D0]]
  exact mul_le_mul_of_nonneg_right hw (Mellin.gap_nonneg _ _)

theorem omitted (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hc : covers A B n m k = true) {E F : Experiment} {r : ℝ≥0}
    (hu : Cover G 14 (liftAt E.warning F.warning r) (rightCap (fun _ => 1))
      rowCap (fun _ => 1) capMass 1) :
    retained A B n m - total n m (sampleGap A B E F r) ≤
      (∑ p ∈ both A n, capS 14 rowCap p) * rearMass B B.size -
      kept G 14 (liftAt E.warning F.warning r) (both A n) (simple B B.size) := by
  have hn := (of_decide_eq_true hc).1
  rw [retained,total,← sum_sub_distrib,kept,twice ha hn,twice ha hn,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hq,he⟩ := prefix_ok hc (mem_range.mp hi)
  have h₁ := restrict_row hg hu (pick A i) hq
  have h₂ := restrict_row hg hu (reflect (pick A i)) hq
  have h₃ := row_pair hg ha hb ((mem_range.mp hi).trans_le hn) hq he E F r
  unfold rowSum at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

/- The rational cap uses the same 48 entries as the Cartesian proof.
    This verification is reduced directly by the Lean kernel. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cap_upper : capMass ≤ 83535026125/10^9 := by
  apply cap_upper_of (n:=48)
  decide +kernel

theorem cap_partial {G : Densities} (hg : Canonical G) (X : Finset Key) :
    ∑ i ∈ X, capS 14 rowCap i ≤ 100 := by
  refine (partial_excess hg width_pos le_rfl (by norm_num : (0:ℝ)<14)
    rowCap_nn cap_sum X).trans ?_
  have h := toll_nn width_pos (by norm_num : (0:ℝ)<14)
  calc
    _ ≤ 83535026125/10^9*(1+3/10^16:ℝ) := by gcongr <;> first | exact cap_upper | exact toll14
    _ ≤ _ := by norm_num

/-- The extra charge for omitted pairs cancels the Cartesian product in
    the existing error estimate, leaving just the retained mass. -/
theorem loss_bound (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hc : covers A B n m k = true) :
    chargeError G 14 1 (fun _ => 1) (both A n) (simple B B.size) +
      (∑ p ∈ both A n, capS 14 rowCap p) * rearMass B B.size - retained A B n m ≤
      (k:ℝ)/10^12 := by
  have hw := covered hg ha hb hc
  have ht := toll_nn width_pos (by norm_num : (0:ℝ)<14)
  have he := total_first hg ha (of_decide_eq_true hc).1
  have hu := cap_partial hg (both A n)
  have h₁ := mul_le_mul_of_nonneg_right cap_upper ht
  have h₂ := mul_le_mul_of_nonneg_right he ht
  have h₃ := mul_le_mul_of_nonneg_right hu ht
  unfold chargeError loss rearMass
  dsimp only
  linarith only [h₁,h₂,h₃,toll14,cap_upper,hw]

theorem grid (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hc : covers A B n m k = true) {E F : Experiment} {r : ℝ≥0}
    (h : E.Calibrated) (d : F.Calibrated) (hp : E.prior = F.prior)
    (hs : Safe E.warning r) :
    (∫ z, liftAt E.warning F.warning r z ∂(frame G).law) ≤
      total n m (sampleGap A B E F r) + (k:ℝ)/10^12 := by
  have hw : E.warning.prior = F.warning.prior := by
    rw [Experiment.warning_prior,Experiment.warning_prior,hp]
  have hv : CoversPowers E.warning r (fun _ => 1) :=
    fun j => exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (prior_le _ (by positivity))))
  have hb' : HasSum (fun j => (1:ℝ)*Mesh.mass j) 1 :=
    by simpa only [one_mul] using mass_series
  have h₀ : (0:ℝ) < 14 := by norm_num
  have hu := Analytic.cover (h.power 1) (d.power 1) hw hs hg h₀ hv hb'
  apply (grid_bound (h.power 1) (d.power 1) hw hs hg h₀ hv hb'
    (both A n) (simple B B.size)).trans
  change kept G 14 (liftAt E.warning F.warning r) (both A n) (simple B B.size) +
    chargeError G 14 1 (fun _ => 1) (both A n) (simple B B.size) ≤ _
  linarith only [omitted (E:=E) (F:=F) (r:=r) hg ha hb hc hu,loss_bound hg ha hb hc]

#print axioms TrackStairGrid.grid
end TrackStairGrid
