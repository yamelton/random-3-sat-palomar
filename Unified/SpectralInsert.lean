module
public import Unified.SpectralPath
import all Unified.SpectralPath
@[expose] public section


/-! Adding one warning to the first of two actual finite rows. -/
open Set MeasureTheory Filter
noncomputable section
namespace Stationarity.PoissonMix
open Signs AddClause

def glue (z : Pair) : Square := flipPair (pairProduct (flipPair z.1,flipPair z.2))

theorem glue_m : Measurable glue :=
  flipPair_meas.comp (measurable_pairProduct.comp (flipPair_meas.prodMap flipPair_meas))

def joined (A W : Law) : Law := flipLaw (mulLaw (flipLaw A) (flipLaw W))

theorem joined_measure (A W : Law) :
    (joined A W : Measure Square) = ((A : Measure Square).prod (W : Measure Square)).map glue := by
  rw [joined,flipLaw, ProbabilityMeasure.toMeasure_map,mulLaw_measure,flipLaw,flipLaw,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_prod_map _ _ flipPair_meas flipPair_meas,
    Measure.map_map measurable_pairProduct (flipPair_meas.prodMap flipPair_meas),
    Measure.map_map flipPair_meas (measurable_pairProduct.comp (flipPair_meas.prodMap flipPair_meas))]
  rfl

theorem flip_invol (A : Law) : flipLaw (flipLaw A) = A := by
  apply Subtype.ext
  change (flipLaw (flipLaw A) : Measure Square) = _
  rw [flipLaw,ProbabilityMeasure.toMeasure_map,flipLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map flipPair_meas flipPair_meas]
  have e : flipPair ∘ flipPair = id := by
    funext p; simp [flipPair,flipUnit,Subtype.ext_iff]
  rw [e,Measure.map_id]
  rfl

theorem joined_zero (W : Law) : joined (fixedRow 1 W 0) W = W := by
  apply Subtype.ext
  change (joined _ _ : Measure Square) = _
  rw [joined_measure]
  change ((Measure.dirac ((0,0):Square)).prod (W : Measure Square)).map glue = _
  rw [Measure.dirac_prod, Measure.map_map glue_m (show Measurable (Prod.mk ((0,0):Square) : Square → Pair) by fun_prop)]
  have e : glue ∘ Prod.mk ((0,0):Square) = id := by
    funext p
    ext <;> simp [glue,flipPair,flipUnit,pairProduct]
  rw [e,Measure.map_id]
  rfl

theorem joined_row (d : ℕ) (Q : Law) (n : ℕ) :
    joined (fixedRow d Q n) (warning d Q) = fixedRow d Q (n+1) := by
  cases n with
  | zero =>
    change joined (fixedRow 1 (warning d Q) 0) (warning d Q) = flipLaw (flipLaw (warning d Q))
    rw [joined_zero,flip_invol]
  | succ n =>
    rw [joined,fixedRow,flip_invol]
    rfl

theorem joined_calibrated {A W : Law} (ca : Calibrated (A : Measure Square))
    (cw : Calibrated (W : Measure Square)) : Calibrated (joined A W : Measure Square) :=
  flipLaw_calibrated (starClause_calibrated (flipLaw_calibrated ca) (flipLaw_calibrated cw) 1)

def insert (v : Pair × Square) : Pair := (glue (v.1.1,v.2),v.1.2)

theorem insert_m : Measurable insert :=
  (glue_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

theorem insert_law (A B W : Law) :
    (((A : Measure Square).prod (B : Measure Square)).prod (W : Measure Square)).map insert =
      (joined A W : Measure Square).prod (B : Measure Square) := by
  have E : (((A : Measure Square).prod (B : Measure Square)).prod (W : Measure Square)).map
      (fun z => ((z.1.1,z.2),z.1.2)) =
        ((A : Measure Square).prod (W : Measure Square)).prod (B : Measure Square) := by
    let a : Measure Square := A
    let b : Measure Square := B
    let w : Measure Square := W
    have e₁ := measurePreserving_prodAssoc a b w
    have e₂ := (measurePreserving_prodAssoc a w b).symm
    have e₃ : (a.prod (b.prod w)).map (Prod.map id Prod.swap) = a.prod (w.prod b) := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_swap,Measure.map_id,Measure.prod_swap]
    have e₄ := e₂.map_eq
    rw [← e₃,← e₁.map_eq,Measure.map_map (measurable_id.prodMap measurable_swap) e₁.measurable,
      Measure.map_map e₂.measurable ((measurable_id.prodMap measurable_swap).comp e₁.measurable)] at e₄
    exact e₄
  have hg : Measurable (fun z : Pair × Square => ((z.1.1,z.2),z.1.2)) := by fun_prop
  have e := Measure.map_prod_map ((A : Measure Square).prod (W : Measure Square))
    (B : Measure Square) glue_m measurable_id
  rw [Measure.map_id] at e
  rw [joined_measure,e]
  rw [← E,Measure.map_map (glue_m.prodMap measurable_id) hg]
  rfl

theorem insert_site (z : Pair) (p : Square) :
    site (insert (z,p)) = updated (Z (pri z)) (Z (post z)) (out z).1 (out z).2 p := by
  rw [site,updated,out,← insert_normalizer,← insert_normalizer]
  congr 1 <;> simp only [Z,pri,post,insert,glue,pairProduct,flipPair,flipUnit] <;> ring

theorem raw_integral {A B W : Law} {d : ℕ} (ca : Calibrated (A : Measure Square))
    (cb : Calibrated (B : Measure Square)) (cw : Calibrated (W : Measure Square))
    (hb : PriorSurvival B) :
    Integrable (raw d W) ((A : Measure Square).prod (B : Measure Square)) ∧
    (∫ z, raw d W z ∂(A : Measure Square).prod (B : Measure Square)) =
      ∫ z, site z ∂(joined A (warning d W) : Measure Square).prod (B : Measure Square) := by
  let J := joined A (warning d W)
  let f (p : Square) := bracket (1-(p.1:ℝ)) (1-(p.2:ℝ))
  have hm : Measurable f := by unfold f bracket; fun_prop
  have hc : Calibrated (J : Measure Square) :=
    joined_calibrated ca (starClause_calibrated cw cw (d-1))
  have hi : Integrable f (mulLaw B J : Measure Square) :=
    clause_bracket_integrable (starClause_calibrated cb hc 1) (hb.mulLaw J).1 (hb.mulLaw J).2
  have hg : Measurable site := by unfold site bracket; fun_prop
  have h : Integrable site ((J : Measure Square).prod (B : Measure Square)) := by
    rw [mulLaw_measure,← Measure.prod_swap,
      integrable_map_measure hm.aestronglyMeasurable measurable_pairProduct.aemeasurable,
      integrable_map_measure (hm.comp measurable_pairProduct).aestronglyMeasurable
        measurable_swap.aemeasurable] at hi
    refine hi.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_def,f,pairProduct,site,Z,pri,post,Prod.fst_swap,Prod.snd_swap]
    rw [mul_comm (x.2.1:ℝ),mul_comm (x.2.2:ℝ)]
  unfold J at h
  rw [← insert_law,integrable_map_measure hg.aestronglyMeasurable insert_m.aemeasurable] at h
  rw [← insert_law,integral_map insert_m.aemeasurable hg.aestronglyMeasurable,
    integral_prod (fun x : Pair × Square => site (insert x)) h]
  have e : (fun z : Pair => ∫ p, site (insert (z,p)) ∂(warning d W : Measure Square)) =
      raw d W := by
    funext z; simp_rw [insert_site]; rfl
  rw [← e]
  exact ⟨h.integral_prod_left,rfl⟩

end Stationarity.PoissonMix
