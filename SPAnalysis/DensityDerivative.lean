module
public import SPAnalysis.SiteVariation
import all SPAnalysis.SiteVariation
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal BigOperators

namespace SurveyPropagation

private theorem site_cost_bound (a b : Factor) : |siteCost a b| ≤ (a:ℝ)⁻¹ := by
  have h₀ := normalizer_pos a b
  have h₁ : normalizer a b ≤ 1 := by unfold normalizer; nlinarith [mul_nonneg (sub_nonneg.mpr a.2.2) (sub_nonneg.mpr b.2.2)]
  have ha : (a:ℝ) ≤ normalizer a b := by unfold normalizer; nlinarith [mul_nonneg b.2.1.le (sub_nonneg.mpr a.2.2)]
  unfold siteCost
  rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos h₀.le h₁)),← Real.log_inv]
  exact (show Real.log (normalizer a b)⁻¹ ≤ (normalizer a b)⁻¹ by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)]).trans ((inv_le_inv₀ h₀ a.2.1).mpr ha)

private theorem log_scaled_bound (p q : Message) : |logCost (scaled p q)| ≤ (1-(p:ℝ))⁻¹ := by
  rw [abs_of_nonneg (logCost_nonneg _)]
  apply (logCost_le_inverse _).trans
  apply (inv_le_inv₀ (sub_pos.mpr (scaled p q).2.2) (sub_pos.mpr p.2.2)).mpr
  exact sub_le_sub_left (mul_le_of_le_one_right p.2.1 q.2.2.le) _

private theorem scaled_comm (p q : Message) : scaled p q=scaled q p := Subtype.ext (mul_comm _ _)

private theorem complement_cost (a b : Factor) : logCost (scaled (signComplement a) (signComplement b)) = siteCost b a := by
  unfold logCost scaled signComplement siteCost normalizer
  dsimp
  congr 2
  ring

set_option maxHeartbeats 1400000 in
/-- Join an independent warning to one of the two fields. After subtracting
the old cost the true increment is the log cost of the warning times an
independent draw from the genuine SP output. -/
theorem added_site_gain (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (hi : finiteInverse x) :
    let w := productLaw (k-1) (by omega) x
    let rate := countRate k α
    addedSite rate w-poissonSite rate w = ∫ ab : Message × Message, logCost (scaled ab.1 ab.2)
      ∂(update k hk α x : Measure Message).prod (w : Measure Message) := by
  let w := productLaw (k-1) (by omega) x
  let rate := countRate k α
  let ν := signLaw rate w
  let P : Measure Message := w
  let μ : Measure Factor := ν
  let ξ := (μ.prod μ).prod P
  let old (z : (Factor × Factor) × Message) := siteCost z.1.2 z.1.1
  let inc (z : (Factor × Factor) × Message) := logCost (scaled z.2 (root z.1.2 z.1.1))
  let rootSwap (ab : Factor × Factor) := root ab.2 ab.1
  have rootM : Measurable rootSwap := measurable_root.comp measurable_swap
  have hm : Measurable (fun ab : Message × Message => logCost (scaled ab.1 ab.2)) :=
    (show Measurable logCost by unfold logCost; fun_prop).comp measurable_scaled
  have insM : Measurable (fun ap : Factor × Message => signComplement (insert ap.1 ap.2)) := by
    apply measurable_signComplement.comp
    unfold insert; fun_prop
  have hw : finiteInverse w := finiteInverse_productLaw _ _ x hi
  have oldInt : Integrable old ξ := by
    have hb := ((sign_inverse rate w hw).1.comp_snd μ).comp_fst P
    apply hb.mono' (by apply Measurable.aestronglyMeasurable; unfold old siteCost normalizer; fun_prop)
    exact ae_of_all _ fun z => site_cost_bound z.1.2 z.1.1
  have incInt : Integrable inc ξ := by
    apply (hw.comp_snd (μ.prod μ)).mono' (by
      apply Measurable.aestronglyMeasurable
      exact hm.comp (measurable_snd.prodMk (rootM.comp measurable_fst)))
    exact ae_of_all _ fun z => log_scaled_bound z.2 (root z.1.2 z.1.1)
  let J (v : Factor × (Factor × Message)) := logCost (scaled (signComplement v.1) (signComplement (insert v.2.1 v.2.2)))
  have aug : addedSite rate w = ∫ z, old z+inc z ∂ξ := by
    have hand : addedSite rate w = ∫ v, J v ∂μ.prod (μ.prod P) := by
      unfold addedSite complementLaw addedComplement
      simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Function.comp_def]
      rw [Measure.map_prod_map _ _ measurable_signComplement insM,integral_map (measurable_signComplement.prodMap insM).aemeasurable hm.aestronglyMeasurable]
      rfl
    rw [hand,← (measurePreserving_prodAssoc μ μ P).integral_comp' J]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    change logCost (scaled (signComplement z.1.1) (signComplement (insert z.1.2 z.2))) = siteCost z.1.2 z.1.1+logCost (scaled z.2 (root z.1.2 z.1.1))
    rw [complement_cost]
    linarith only [site_increment z.1.2 z.1.1 z.2]
  have base : (∫ z, old z ∂ξ) = poissonSite rate w := by
    have h := integral_fun_fst (μ := μ.prod μ) (ν := P) (fun ab : Factor × Factor => siteCost ab.2 ab.1)
    have h' := integral_prod_swap (μ := μ) (ν := μ) (fun ab : Factor × Factor => siteCost ab.1 ab.2)
    calc _ = ∫ ab : Factor × Factor, siteCost ab.2 ab.1 ∂μ.prod μ := by
           simpa only [measureReal_univ_eq_one,one_smul] using h
         _ = _ := h'
  have mapped : (update k hk α x : Measure Message) = Measure.map rootSwap (μ.prod μ) := by
    change Measure.map (fun ab : Factor × Factor => root ab.1 ab.2) (μ.prod μ) = _
    have sw := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).map_eq
    calc _ = Measure.map (fun ab : Factor × Factor => root ab.1 ab.2) (Measure.map Prod.swap (μ.prod μ)) := by rw [sw]
         _ = _ := Measure.map_map measurable_root measurable_swap
  have gain : (∫ z, inc z ∂ξ) = ∫ ab : Message × Message, logCost (scaled ab.1 ab.2) ∂(update k hk α x : Measure Message).prod P := by
    have m : (Measure.map rootSwap (μ.prod μ)).prod P = Measure.map (Prod.map rootSwap id) ξ := by
      simpa only [Measure.map_id] using Measure.map_prod_map (μ.prod μ) P rootM measurable_id
    rw [mapped,m,integral_map (rootM.prodMap measurable_id).aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun z => congrArg logCost (scaled_comm _ _)
  change addedSite rate w-poissonSite rate w = _
  rw [aug,integral_add oldInt incInt,base,add_sub_cancel_left]
  exact gain


/-- Density derivative of the actual score at a fixed input law. The first
integral couples an independent fresh warning to the true output message. -/
theorem score_density_derivative (k : ℕ) (hk : 2 < k) (x : Law) (hi : finiteInverse x)
    (t : ℝ) (ht : 0 < t) :
    let w := productLaw (k-1) (by omega) x
    let G := ∫ ab : Message × Message, logCost (scaled ab.1 ab.2) ∂(update k hk t.toNNReal x : Measure Message).prod w
    HasDerivAt (fun v : ℝ => score k hk v.toNNReal x)
      ((k:ℝ)*G-((k-1:ℕ):ℝ)*clauseSlope k (by omega) x) t := by
  let w := productLaw (k-1) (by omega) x
  let c := (k:ℝ)/2
  let r := countRate k t.toNNReal
  let C := clauseSlope k (by omega) x
  let G := ∫ ab : Message × Message, logCost (scaled ab.1 ab.2) ∂(update k hk t.toNNReal x : Measure Message).prod (w : Measure Message)
  have cp : 0 < c := div_pos (by exact_mod_cast (by omega : 0 < k)) (by norm_num)
  have eqrate (v : ℝ) (hv : 0 < v) : (c*v).toNNReal = countRate k v.toNNReal := by
    apply NNReal.eq
    simp only [Real.coe_toNNReal _ (mul_pos cp hv).le,countRate,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat,Real.coe_toNNReal _ hv.le]
    dsimp [c]; ring
  have raw := poisson_site_derivative w (finiteInverse_productLaw _ _ x hi) (c*t) (mul_pos cp ht)
  rw [eqrate t ht] at raw
  have gain : addedSite r w - poissonSite r w = G := added_site_gain k hk t.toNNReal x hi
  rw [gain] at raw
  have ch := raw.comp t ((hasDerivAt_id t).const_mul c)
  have clause := (((hasDerivAt_id t).const_mul ((k-1:ℕ):ℝ)).mul_const C)
  have combined := ch.sub clause
  change HasDerivAt _ ((k:ℝ)*G-((k-1:ℕ):ℝ)*C) t
  have eqn : 2*G*(c*1)-((k-1:ℕ):ℝ)*1*C = (k:ℝ)*G-((k-1:ℕ):ℝ)*C := by dsimp [c]; ring
  rw [← eqn]
  apply combined.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with v hv
  change poissonSite (countRate k v.toNNReal) w-((k-1:ℕ):ℝ)*(v.toNNReal:ℝ)*C = poissonSite (c*v).toNNReal w-((k-1:ℕ):ℝ)*v*C
  rw [eqrate v hv, Real.coe_toNNReal _ hv.le]

/-- The full moment formula for the fixed-input density derivative,
with summability of the displayed series. -/
theorem score_density_series (k : ℕ) (hk : 2 < k) (x : Law) (hi : finiteInverse x) (t : ℝ) (ht : 0 < t) :
    let d := update k hk t.toNNReal x
    let terms (j : ℕ) := ((k:ℝ)*moment d (j+1)*moment x (j+1)^(k-1)-((k-1:ℕ):ℝ)*moment x (j+1)^k)/(j+1:ℕ)
    Summable terms ∧ HasDerivAt (fun v : ℝ => score k hk v.toNNReal x) (∑' j, terms j) t := by
  let d := update k hk t.toNNReal x
  let w := productLaw (k-1) (by omega) x
  have lhs := mixed_log_series d w (inverse_update k hk t.toNNReal x hi).1
  have rhs := clause_series k (by omega) x hi
  have sums := (lhs.mul_left (k:ℝ)).sub (rhs.mul_left ((k-1:ℕ):ℝ))
  have terms (j : ℕ) : (k:ℝ)*(moment d (j+1)*moment w (j+1)/(j+1:ℕ))-((k-1:ℕ):ℝ)*slopeTerm k x j =
      ((k:ℝ)*moment d (j+1)*moment x (j+1)^(k-1)-((k-1:ℕ):ℝ)*moment x (j+1)^k)/(j+1:ℕ) := by
    unfold w slopeTerm
    rw [productLaw_moment]
    ring
  simp_rw [terms] at sums
  exact ⟨sums.summable,sums.tsum_eq.symm ▸ score_density_derivative k hk x hi t ht⟩

/-- At a fixed law the fixed-input density derivative becomes exactly the
clause slope. This conclusion does not assume differentiability of the
selected branch. -/
theorem fixed_input_derivative (k : ℕ) (hk : 2 < k) (x : Law) (hi : finiteInverse x)
    (t : ℝ) (ht : 0 < t) (fixed : update k hk t.toNNReal x=x) :
    HasDerivAt (fun v : ℝ => score k hk v.toNNReal x) (clauseSlope k (by omega) x) t := by
  let w := productLaw (k-1) (by omega) x
  have h := score_density_derivative k hk x hi t ht
  dsimp only at h
  rw [fixed] at h
  have hs := mixed_log_series x w hi
  have term (j : ℕ) : moment x (j+1)*moment w (j+1)/(j+1:ℕ) = slopeTerm k x j := by
    unfold w slopeTerm
    rw [productLaw_moment,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
  simp_rw [term] at hs
  have gain := hs.unique (clause_series k (by omega) x hi)
  change (∫ ab : Message × Message, logCost (scaled ab.1 ab.2) ∂(x : Measure Message).prod (w : Measure Message)) = clauseSlope k (by omega) x at gain
  rw [gain,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at h
  convert h using 1
  ring

end SurveyPropagation
