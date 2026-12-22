module
public import ThreeSat.Tree.Mixture
import all ThreeSat.Tree.Mixture
public import ThreeSat.MeanSeries
import all ThreeSat.MeanSeries
@[expose] public section


/-!
Comparison by distinguishing a point of an ordered Poisson sample.
Only the deletion bound is required, so the output may retain arbitrary
additional information.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal
noncomputable section

namespace ThreeSat.Tree

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

def markAt {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → Ω) :=
  (x i, fun j : Fin n => x (i.succAbove j))

theorem mark_law {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (markAt (Ω := Ω) i) (copies μ (n+1)) (μ.prod (copies μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ => μ) i

theorem distinguished_mean {n : ℕ} (i : Fin (n+1)) {g : Ω × (Fin n → Ω) → ℝ}
    (hi : Integrable g (μ.prod (copies μ n))) :
    Mean (copies μ (n+1)) (fun x => g (markAt i x)) (∫ y, g y ∂μ.prod (copies μ n)) := by
  refine ⟨((mark_law μ i).integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  have he := integral_map (mark_law μ i).measurable.aemeasurable (f := g)
    (by rw [(mark_law μ i).map_eq]; exact hi.aestronglyMeasurable)
  rw [(mark_law μ i).map_eq] at he
  exact he.symm

theorem poisson_delete (r : ℝ≥0) {T : Output Ω Γ} (hT : ∀ n, Measurable (T n))
    {f : Γ → ℝ} {g : Ω × Γ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hf' : ∀ y, |f y| ≤ A) (hg' : ∀ y, |g y| ≤ B)
    (hz : ∀ x, f (T 0 x) = 0)
    (hs : ∀ n (x : Fin (n+1) → Ω), f (T (n+1) x) ≤
      ∑ i, g (x i,T n (fun j => x (i.succAbove j)))) :
    (∫ z, f z ∂mix r μ T) ≤ (r:ℝ) * (∫ p, g p ∂μ.prod (mix r μ T)) := by
  let G (z : Γ) := ∫ m, g (m,z) ∂μ
  have hG : Measurable G := hg.stronglyMeasurable.integral_prod_left'.measurable
  have hgb : ∀ z, |G z| ≤ B := by
    intro z
    apply abs_le.mpr
    have hg₀ := bounded (μ := μ) (g := fun m => g (m,z)) (by fun_prop)
      (fun m => hg' (m,z))
    have hm := Mean.of_int hg₀
    exact ⟨(Mean.const μ (-B)).mono hm (fun m => (abs_le.mp (hg' (m,z))).1),
      hm.mono (Mean.const μ B) (fun m => (abs_le.mp (hg' (m,z))).2)⟩
  letI : IsProbabilityMeasure (mix r μ T) := mix_prob r μ hT
  rw [integral_prod_symm g (bounded hg hg')]
  apply poisson_compare (mix_series r μ hT hf (bounded hf hf'))
    (mix_series r μ hT hG (bounded hG hgb))
  · simp [hz]
  intro n
  let Q (x : Ω × (Fin n → Ω)) := g (x.1,T n x.2)
  have ih : Integrable Q (μ.prod (copies μ n)) :=
    bounded (hg.comp (measurable_fst.prodMk ((hT n).comp measurable_snd))) (fun _ => hg' _)
  have hm := Mean.finite_sum (f := fun i x => Q (markAt i x))
    (a := fun _ => ∫ y, Q y ∂μ.prod (copies μ n)) univ
    (fun i _ => distinguished_mean μ i ih)
  have hn : Integrable (fun x => f (T (n+1) x)) (copies μ (n+1)) :=
    bounded (hf.comp (hT _)) (fun _ => hf' _)
  have he := (Mean.of_int hn).mono hm (hs n)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,integral_prod_symm Q ih] at he
  exact he

end ThreeSat.Tree
