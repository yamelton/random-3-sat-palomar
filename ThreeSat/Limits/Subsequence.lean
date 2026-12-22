module
public import ThreeSat.Limits.Signs
import all ThreeSat.Limits.Signs
@[expose] public section


/-! Auxiliary subsequences of the diagonal construction. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Limits

variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
   {P : ℕ → Law Ω} {μ : Measure Ω}


def stretch (m : ℕ → ℕ) (n : ℕ) :=
  if h : ∃ k, m k = n then h.choose else n

theorem stretch_apply {m : ℕ → ℕ} (hm : StrictMono m) (n : ℕ) : stretch m (m n) = n := by
  let h : ∃ k, m k = m n := ⟨n,rfl⟩
  rw [stretch,dif_pos h]
  exact hm.injective h.choose_spec

theorem stretch_tendsto {m : ℕ → ℕ} (hm : StrictMono m) : Tendsto (stretch m) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (m k)] with n hn
  rw [stretch]
  split
  · rename_i h
    exact hm.le_iff_le.mp (hn.trans_eq h.choose_spec.symm)
  exact (hm.id_le k).trans hn

theorem Poisson.subsequence {G : ℕ → ℝ → ℝ → ℝ} {a : ℝ} (h : Poisson G a)
    {m : ℕ → ℕ} (hm : StrictMono m) : Poisson (G ∘ m) a := by
  intro u v b c hu hv hb hc
  have hh := h (fun n => hu (stretch m n)) (fun n => hv (stretch m n))
    (hb.comp (stretch_tendsto hm)) (hc.comp (stretch_tendsto hm))
  simpa only [Function.comp_def,stretch_apply hm] using hh.comp hm.tendsto_atTop

open Survey Tree
theorem Standard.subsequence {S : ℕ → Scheme} {T : Process} (h : Standard S T)
    {m : ℕ → ℕ} (hm : StrictMono m) : Standard (S ∘ m) T :=
  ⟨fun i => (h.pool i).comp hm.tendsto_atTop,
    Poisson.subsequence h.sites hm,Poisson.subsequence h.sockets hm⟩

end ThreeSat.Limits
