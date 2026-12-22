module
public import SPAnalysis.Continuity
import all SPAnalysis.Continuity
public import Mathlib.Topology.Order.Compact
@[expose] public section


noncomputable section
open MeasureTheory Filter Set Function
open scoped BigOperators Topology NNReal

namespace SurveyPropagation

def squaredDistance (w : ℕ → ℝ) (x y : Law) : ℝ :=
  ∑' j, w j*(moment x (j+1)-moment y (j+1))^2

theorem squaredDistance_continuous (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w) :
    Continuous (fun xy : Law × Law => squaredDistance w xy.1 xy.2) := by
  have cap (x : Law) (h : ℕ) : moment x h ≤ 1 := by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul,moment] using
      integral_mono (integrable_monomial x h) (integrable_const (μ := (x : Measure Message)) (1:ℝ))
        (fun r => pow_le_one₀ r.2.1 r.2.2.le)
  apply continuous_tsum (fun j => continuous_const.mul
    ((((moment_continuous (j+1)).comp continuous_fst).sub ((moment_continuous (j+1)).comp continuous_snd)).pow 2)) hs
  intro j xy
  change ‖w j*(moment xy.1 (j+1)-moment xy.2 (j+1))^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw _) (sq_nonneg _))]
  apply mul_le_of_le_one_right (hw j)
  have hl := moment_nonneg xy.1 (j+1)
  have hr := moment_nonneg xy.2 (j+1)
  have hu := cap xy.1 (j+1)
  have hv := cap xy.2 (j+1)
  nlinarith [mul_nonneg (show 0 ≤ 1+(moment xy.1 (j+1)-moment xy.2 (j+1)) by linarith)
    (show 0 ≤ 1-(moment xy.1 (j+1)-moment xy.2 (j+1)) by linarith)]

/-- For the concrete SP update and the concrete weighted moment expression,
weak compactness, entry, invariance and the numerical contraction inequality
suffice. No choice of a compatible complete metric is an input. -/
theorem selected_from_moment_contraction (k : ℕ) (hk : 2 < k) (α : ℝ≥0)
    (K : Set Law) (hK : IsCompact K) (N : ℕ) (hN : ordinary k hk α N ∈ K)
    (hi : MapsTo (update k hk α) K K) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1)
    (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (hs : Summable w)
    (hc : ∀ x ∈ K, ∀ y ∈ K, squaredDistance w (update k hk α x) (update k hk α y) ≤ q*squaredDistance w x y) :
    ∃ η ∈ K, update k hk α η = η ∧ Tendsto (ordinary k hk α) atTop (𝓝 η) ∧
      ∀ v ∈ K, update k hk α v = v → v = η := by
  let T := update k hk α
  let d := squaredDistance w
  have pos (x y : Law) : 0 ≤ d x y := tsum_nonneg fun j => mul_nonneg (hw j).le (sq_nonneg _)
  have sep (x y : Law) : d x y=0 ↔ x=y := moment_distance_zero w hw hs
  have cd := squaredDistance_continuous w (fun j => (hw j).le) hs
  have cT : Continuous T := update_continuous k hk α
  have res : Continuous (fun x => d x (T x)) := cd.comp (continuous_id.prodMk cT)
  obtain ⟨η,hη,minimal⟩ := hK.exists_isMinOn ⟨_,hN⟩ res.continuousOn
  have a : d η (T η) ≤ d (T η) (T (T η)) := minimal (hi hη)
  have b : d (T η) (T (T η)) ≤ q*d η (T η) := hc _ hη _ (hi hη)
  have fixed : T η=η := by
    apply Eq.symm
    apply (sep _ _).mp
    apply le_antisymm _ (pos _ _)
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hq) hn]
  refine ⟨η,hη,fixed,?_,?_⟩
  · let z := ordinary k hk α N
    have mem (n : ℕ) : T^[n] z ∈ K := hi.iterate n hN
    have geom (n : ℕ) : d (T^[n] z) η ≤ q^n*d z η := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply',pow_succ]
        have h := hc _ (mem n) η hη
        change d (T (T^[n] z)) (T η) ≤ q*d (T^[n] z) η at h
        rw [fixed] at h
        exact h.trans (by simpa only [mul_left_comm, mul_assoc, mul_comm] using mul_le_mul_of_nonneg_left ih hq₀)
    have lim : Tendsto (fun n => d (T^[n] z) η) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => pos _ _) geom
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).mul_const (d z η)
    have orbit : Tendsto (fun n => T^[n] z) atTop (𝓝 η) := by
      apply tendsto_nhds.mpr
      intro U oU hU
      by_cases hne : (K ∩ Uᶜ).Nonempty
      · have cd' : Continuous (fun y => d y η) := cd.comp (continuous_id.prodMk continuous_const)
        obtain ⟨v,hv,least⟩ := (hK.inter_right oU.isClosed_compl).exists_isMinOn hne cd'.continuousOn
        have dp : 0 < d v η := (pos v η).lt_of_ne (fun h => hv.2 ((sep v η).mp h.symm ▸ hU))
        exact (lim.eventually_lt_const dp).mono fun n hn => by
          by_contra hbad
          exact (not_le_of_gt hn) (least ⟨mem n,hbad⟩)
      · exact Filter.Eventually.of_forall fun n => by
          by_contra hbad
          exact hne ⟨_,mem n,hbad⟩
    apply (tendsto_add_atTop_iff_nat N).mp
    convert orbit using 1
    funext n
    exact Function.iterate_add_apply T n N initial
  · intro v hv hvFix
    have h := hc v hv η hη
    change d (T v) (T η) ≤ q*d v η at h
    change T v=v at hvFix
    rw [hvFix,fixed] at h
    apply (sep v η).mp
    apply le_antisymm _ (pos _ _)
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hq) hn]

/-- On any one common compact class, uniqueness of the true fixed law and
joint continuity of SP give weak continuity of the selected branch. -/
theorem selected_continuous_on_panel (k : ℕ) (hk : 2 < k) (S : Set ℝ) (K : Set Law)
    (compact : IsCompact K) (η : ℝ → Law) (member : ∀ t ∈ S, η t ∈ K)
    (fixed : ∀ t ∈ S, update k hk t.toNNReal (η t) = η t)
    (unique : ∀ t ∈ S, ∀ x ∈ K, update k hk t.toNNReal x = x → x = η t) : ContinuousOn η S := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  rw [continuousOn_iff_continuous_restrict,continuous_iff_isClosed]
  intro F hF
  let R (p : S × K) := update k hk p.1.val.toNNReal p.2.val
  have c₁ : Continuous (fun p : S × K => p.1.val.toNNReal) := continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
  have c₂ : Continuous (fun p : S × K => p.2.val) := continuous_subtype_val.comp continuous_snd
  have cc := Continuous.comp (f := fun p : S × K => (p.1.val.toNNReal,p.2.val))
    (g := fun z : ℝ≥0 × Law => update k hk z.1 z.2) (update_joint_continuous k hk) (c₁.prodMk c₂)
  have cR : Continuous R := cc
  let A := {p : S × K | R p = p.2.val} ∩ {p | p.2.val ∈ F}
  have closed : IsClosed A := (isClosed_eq cR c₂).inter (hF.preimage c₂)
  have eqn : S.restrict η ⁻¹' F = Prod.fst '' A := by
    ext t
    constructor
    · intro ht
      exact ⟨(t,⟨η t.val,member t.val t.property⟩),⟨fixed t.val t.property,ht⟩,rfl⟩
    · rintro ⟨⟨t',v⟩,hv,rfl⟩
      have e := unique t'.val t'.property v.val v.property hv.1
      change η t'.val ∈ F
      rw [← e]
      exact hv.2
  rw [eqn]
  exact isClosedMap_fst_of_compactSpace A closed

end SurveyPropagation
