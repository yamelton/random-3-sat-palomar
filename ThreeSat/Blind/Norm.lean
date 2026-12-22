module
public import ThreeSat.Blind.Joint
import all ThreeSat.Blind.Joint
@[expose] public section


/-! A finite weighted supremum norm, and comparison with its
one-step image. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


variable {E Ω : Experiment} {P : Process} {t p K : ℝ}

def below (E : Experiment) (K : ℝ) :=
  ∀ {t p : ℝ}, t ∈ Ico (0:ℝ) 1 → p ∈ Ico (0:ℝ) 1 →
    incTest E t p ≤ K * weight2 t p

theorem norm_exists (h : E.Calibrated) :
    ∃ K ≥ 0, below E K ∧ ∀ k, below E k → K ≤ k := by
  let S : Set ℝ := {x | ∃ t ∈ Ico (0:ℝ) 1, ∃ p ∈ Ico (0:ℝ) 1,
    x = incTest E t p / weight2 t p}
  have hz : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  have he : incTest E 0 0 / weight2 0 0 ∈ S := ⟨0,hz,0,hz,rfl⟩
  have hb : BddAbove S := by
    let G := ∫ z, xGap z ∂E.law
    have hg : 0 ≤ G := integral_nonneg (fun z => inv_nonneg.mpr (xp z).le)
    refine ⟨G/guardCost,?_⟩
    rintro _ ⟨t,ht,p,hp,rfl⟩
    apply (div_le_iff₀ (weight_pos ht _)).mpr
    apply (inc_upper ht hp _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (guard_le ht p) (div_nonneg hg guard_pos.le))
    rw [← mul_assoc,div_mul_cancel₀ _ guard_pos.ne',mul_comm]
  refine ⟨sSup S,(div_nonneg (inc_nonneg hz hz h) (weight_pos hz 0).le).trans (le_csSup hb he),
    ?_,?_⟩
  · intro t p ht hp
    exact (div_le_iff₀ (weight_pos ht p)).mp (le_csSup hb ⟨t,ht,p,hp,rfl⟩)
  intro k hk
  apply csSup_le ⟨_,he⟩
  rintro _ ⟨t,ht,p,hp,rfl⟩
  exact (div_le_iff₀ (weight_pos ht p)).mpr (hk ht hp)

theorem below_transfer (hk : below E K)
    (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1) (z : Duo) (j : Bool) :
    transfer (incTest E) j t p z ≤ K * transfer weight2 j t p z := by
  rcases high_ok ht j z with hz|hh
  · simp [transfer,prefactor,hz]
  unfold transfer
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hk hh (low_ok hp j z)) (prefactor_nonneg ht hp _ _)

theorem below_both (hk : below E K)
    (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1) (u : Point) (z : Duo) :
    X u ^ 2 * both (incTest E) (t*X u) (p*x u) z ≤
      K * total t p (dataTriple (background (u,z))) (observed (u,z)) := by
  have hh (j : Bool) := below_transfer hk (scale_ok ht u) (prior_ok hp u) z j
  have he (j : Bool) :
      branch j t p (dataTriple (background (u,z))) (observed (u,z)) =
      X u ^ 2 * transfer weight2 j (t*X u) (p*x u) z := rfl
  rw [total,he,he,← mul_add,mul_left_comm K, mul_add K]
  exact mul_le_mul_of_nonneg_left (add_le_add (hh _) (hh _)) (sq_nonneg _)

theorem step_bound (h : E.Calibrated) (he : E.prior = P.data.ν)
    (hf : (Extremum.next h he).c = E.c)
    (hs : Trace (diag E.warning) E.warning Ω P.rate)
    (hK : 0 ≤ K) (hk : below E.warning K)
    (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)
    {f : Sample → ℝ} {d : ℝ} (hm : Mean (trial E Ω P.rate) f d)
    (hg : ∀ u, normalized t p (dataTriple (background u)) (observed u) ≤ f u) :
    incTest E.warning t p ≤ 2*((P.rate:ℝ)*K*weight2 t p*d) := by
  have ha := hm.scale ((P.rate:ℝ)*K*weight2 t p)
  unfold trial at ha
  rw [warning_read ht hp,← ha.eq,integral_prod _ ha.integrable]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono_ae (half_mean ht hp E E).integrable ha.integrable.integral_prod_left
  filter_upwards [ha.integrable.prod_right_ae] with u hu
  have hw := (relation h he hf hs (scale_ok ht u) (prior_ok hp u)).scale (X u ^ 2)
  apply hw.mono (Mean.of_int hu)
  intro z
  have hx := (below_both hk ht hp u z).trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (weight_pos ht p)).mp (hg (u,z))) hK)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using!
    (mul_le_mul_of_nonneg_left hx P.rate.2)

end ThreeSat.Blind

