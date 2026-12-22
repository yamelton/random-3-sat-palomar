module
public import SPAnalysis.FeatureSpace
import all SPAnalysis.FeatureSpace
public import SPAnalysis.ProbeLimit
import all SPAnalysis.ProbeLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace

namespace SurveyPropagation.Fourier

def probeVector (r n : ℕ) : ModeSpace :=
  featureVector (fun i : Fin (r+1) => probeSite (radius n) i) (probeCoef r (radius n))

private def amplitude (r n j : ℕ) : ℝ :=
  signal (fun i : Fin (r+1) => probeSite (radius n) i) (probeCoef r (radius n)) (j+1)

private theorem tail_square (r n j : ℕ) :
    (amplitude r n (j+(r+1)))^2 ≤
      ((leading r)⁻¹)^2*(radius n:ℝ)^2*(1/2:ℝ)^j := by
  let t := (radius n:ℝ)
  have positive := radius_pos n
  have small := radius_half n
  have h := probe_tail r (radius n) positive (j+1)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr (leading_pos r).le) (pow_nonneg positive.le _))).mpr h
  rw [sq_abs] at hsq
  change (signal _ _ (j+(r+1)+1))^2 ≤ _
  rw [show j+(r+1)+1=r+1+(j+1) by omega]
  apply hsq.trans
  have half : t^2 ≤ 1/2 := calc
    t^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ positive.le small _
    _ ≤ _ := by norm_num
  have power := pow_le_pow_left₀ (sq_nonneg t) half j
  calc
    ((leading r)⁻¹*(t^(j+1)))^2 = ((leading r)⁻¹)^2*t^2*(t^2)^j := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left power (by positivity)

theorem probes_near (r m n : ℕ) :
    ‖probeVector r m-probeVector r n‖^2 ≤
      8*((leading r)⁻¹)^2*((radius m:ℝ)^2+(radius n:ℝ)^2) := by
  let A (j : ℕ) := 2*(amplitude r m j-amplitude r n j)^2/((j:ℝ)+1)
  let B := 4*((leading r)⁻¹)^2*((radius m:ℝ)^2+(radius n:ℝ)^2)
  have exactSum : HasSum A (‖probeVector r m-probeVector r n‖^2) :=
    vector_difference_series _ _ _ _
  have same (j : ℕ) (hj : j ≤ r) : amplitude r m j=amplitude r n j := by
    rcases lt_or_eq_of_le hj with lt|eq
    · unfold amplitude
      rw [probe_low r _ (by omega) (by omega),probe_low r _ (by omega) (by omega)]
    · subst j
      unfold amplitude
      rw [probe_target r _ (radius_pos m),probe_target r _ (radius_pos n)]
  have head : ∑ j ∈ Finset.range (r+1), A j=0 := by
    apply Finset.sum_eq_zero
    intro j hj; have h := Finset.mem_range.mp hj
    dsimp only [A]; rw [same j (by omega)]; simp
  have split := exactSum.summable.sum_add_tsum_nat_add (r+1)
  rw [head,zero_add,exactSum.tsum_eq] at split
  have bound (j : ℕ) : A (j+(r+1)) ≤ B*(1/2:ℝ)^j := by
    let a := amplitude r m (j+(r+1))
    let b := amplitude r n (j+(r+1))
    have denom : (1:ℝ) ≤ ((j+(r+1):ℕ):ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have term : A (j+(r+1)) ≤ 2*(a-b)^2 :=
      div_le_self (by positivity) denom
    apply term.trans
    have ss : 2*(a-b)^2 ≤ 4*(a^2+b^2) := by nlinarith only [sq_nonneg (a+b)]
    apply ss.trans
    have h := mul_le_mul_of_nonneg_left (add_le_add (tail_square r m j) (tail_square r n j)) (by norm_num : (0:ℝ) ≤ 4)
    exact h.trans_eq (by unfold B; ring)
  have st := (summable_nat_add_iff (r+1)).mpr exactSum.summable
  have geo := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have cap := st.tsum_le_tsum bound (geo.summable.mul_left B)
  rw [tsum_mul_left,geo.tsum_eq,split] at cap
  exact cap.trans_eq (by unfold B; ring)

theorem probe_cauchy (r : ℕ) : CauchySeq (probeVector r) := by
  let C := 8*((leading r)⁻¹)^2
  have cv : Tendsto (fun n => C*(radius n:ℝ)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0),mul_zero] using (radius_zero.pow 2).const_mul C
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have ev := cv.eventually_lt (tendsto_const_nhds (x := ε^2/2)) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  have sm := hN m hm
  have sn := hN n hn
  have b := probes_near r m n
  change _ ≤ C*(_+_) at b
  linarith only [b,sm,sn]

def coordVector (r : ℕ) : ModeSpace := (cauchySeq_tendsto_of_complete (probe_cauchy r)).choose

theorem probe_vector_limit (r : ℕ) : Tendsto (probeVector r) atTop (𝓝 (coordVector r)) :=
  (cauchySeq_tendsto_of_complete (probe_cauchy r)).choose_spec

private theorem finite_rep {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) (s : Finset (Fin N)) :
    (fun ω => (∑ i ∈ s, c i • seed (P i) : ModeSpace) ω) =ᵐ[frequencyMeasure]
      (fun ω => ∑ i ∈ s, c i*basicFeature (P i) ω) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! (Lp.coeFn_zero ℝ 2 frequencyMeasure)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • seed (P i)) (∑ j ∈ s, c j • seed (P j)),
      Lp.coeFn_smul (c i) (seed (P i)),seed_rep (P i),ih] with ω ha hm hp hsum
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha hm
    rw [ha,hm,hp,hsum]

theorem coordVector_rep (r : ℕ) : (fun ω => coordVector r ω) =ᵐ[frequencyMeasure]
    fun ω => Real.sqrt (density ω.1 ω.2)*(coefficient (node ω.1 ω.2) (r+1)).re := by
  obtain ⟨s,hs,ae⟩ := (tendstoInMeasure_of_tendsto_Lp (probe_vector_limit r)).exists_seq_tendsto_ae
  have samples (n : ℕ) : (fun ω => probeVector r n ω) =ᵐ[frequencyMeasure]
      fun ω => Real.sqrt (density ω.1 ω.2)*probeValue r (radius n) (feature ω.1 ω.2) := by
    filter_upwards [finite_rep (fun i : Fin (r+1) => probeSite (radius n) i) (probeCoef r (radius n)) Finset.univ] with ω h
    change _=∑ i, _ at h
    rw [show probeVector r n ω=(∑ i : Fin (r+1), probeCoef r (radius n) i • seed (probeSite (radius n) i) : ModeSpace) ω from rfl,h]
    simp only [basicFeature,probeValue,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  filter_upwards [ae,ae_all_iff.mpr samples] with ω h all
  have lim := ((feature_limit r ω.1 ω.2).const_mul (Real.sqrt (density ω.1 ω.2))).comp hs.tendsto_atTop
  apply tendsto_nhds_unique h
  exact lim.congr fun j => (all (s j)).symm

end SurveyPropagation.Fourier
