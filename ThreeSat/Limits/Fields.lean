module
public import ThreeSat.Limits.Tracks
import all ThreeSat.Limits.Tracks
@[expose] public section


/-! Division by the two-sign normalizer via positive series. Only
mixed moments of the fields and of one weighted test are needed. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Limits

variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
   {P : ℕ → Law Ω} {μ : Measure Ω}

open Stability

theorem ok_mul {a b : ℝ} (ha : Valid a) (hb : Valid b) : Valid (a*b) :=
  ⟨mul_nonneg ha.1 hb.1,mul_le_one₀ ha.2 hb.1 hb.2⟩

theorem ok_pow {a : ℝ} (ha : Valid a) (j : ℕ) : Valid (a^j) :=
  ⟨pow_nonneg ha.1 j,pow_le_one₀ ha.1 ha.2⟩

def Bimoment (P : ℕ → Law Ω) (μ : Measure Ω) (a b f : Ω → ℝ) :=
  ∀ i j : ℕ, Tracks P μ (fun x => a x ^ i * b x ^ j * f x)

namespace Bimoment
variable {a b f g : Ω → ℝ}

theorem zero (h : Bimoment P μ a b f) : Tracks P μ f :=
  (h 0 0).congr (by simp)

theorem congr (h : Bimoment P μ a b f) (he : ∀ p, f p = g p) : Bimoment P μ a b g :=
  funext he ▸ h

theorem sub (hf : Bimoment P μ a b f) (hg : Bimoment P μ a b g) :
    Bimoment P μ a b (fun x => f x - g x) :=
  fun i j => ((hf i j).sub (hg i j)).congr (by intro; rw [mul_sub])

theorem left (h : Bimoment P μ a b f) : Bimoment P μ a b (fun x => a x*f x) :=
  fun i j => (h (i+1) j).congr (by intro; rw [pow_succ]; ring)

theorem right (h : Bimoment P μ a b f) : Bimoment P μ a b (fun x => b x*f x) :=
  fun i j => (h i (j+1)).congr (by intro; rw [pow_succ]; ring)

theorem missed (h : Bimoment P μ a b f) (k : ℕ) :
    Bimoment P μ a b (fun x => ((1-a x)*(1-b x))^k * f x) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have hu := ih.sub ih.left
    exact (hu.sub hu.right).congr (by intro; rw [pow_succ]; ring)

variable [IsProbabilityMeasure μ] (ma : Measurable a) (mb : Measurable b)
    (ha : ∀ p, a p ∈ Set.Ioc (0:ℝ) 1) (hb : ∀ p, b p ∈ Set.Ioc (0:ℝ) 1)
    (base : Bimoment P μ a b (fun _ => 1))
include ma mb ha hb base

theorem divide (mf : Measurable f) (hf : ∀ p, Valid (f p))
    (h : Bimoment P μ a b (fun x => Stability.norm (a x) (b x)*f x)) :
    Bimoment P μ a b f := by
  intro i j
  let q (x : Ω) := (1-a x)*(1-b x)
  have he (x) : 1 - q x = Stability.norm (a x) (b x) := by
    unfold q Stability.norm; ring
  have hh (x) : q x ∈ Set.Ico (0:ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr (ha x).2) (sub_nonneg.mpr (hb x).2),
      sub_pos.mp (by rw [he]; exact norm_pos (ha x) (hb x))⟩
  refine Tracks.divide hh (fun l => (base.missed l).zero.congr (by intro; rw [mul_one]))
    (by fun_prop) (fun x => ok_mul (ok_mul (ok_pow ⟨(ha x).1.le,(ha x).2⟩ _)
      (ok_pow ⟨(hb x).1.le,(hb x).2⟩ _)) (hf x)) ?_
  intro l
  exact (h.missed l i j).congr (by intro p; rw [he]; unfold q; ring)

theorem raised (mf : Measurable f) (hf : ∀ p, Valid (f p)) (h : Bimoment P μ a b f)
    (k : ℕ) : Bimoment P μ a b (fun x => root (a x) (b x)^k * f x) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have he (p) : Stability.norm (a p) (b p)*root (a p) (b p) = a p*(1-b p) :=
      mul_div_cancel₀ _ (norm_pos (ha p) (hb p)).ne'
    refine divide ma mb ha hb base (by unfold root Stability.norm; fun_prop)
      (fun p => ok_mul (ok_pow (Set.Ico_subset_Icc_self (root_range (ha p) (hb p))) _) (hf p)) ?_
    exact (ih.left.sub ih.left.right).congr (by
      intro p; rw [pow_succ']; simp only [← mul_assoc,he]; ring)

end Bimoment
end ThreeSat.Limits
