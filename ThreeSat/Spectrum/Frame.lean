module
public import ThreeSat.Spectrum.Laws
import all ThreeSat.Spectrum.Laws
@[expose] public section


/-! The weighted Fourier measures satisfy all three kernel identities.
No finiteness of the measure of the first frequency line is assumed. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


variable (D : Densities)

theorem top_integrals {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    Integrable (fun s => atom s a * conj (atom s b)) (topBand D).law ∧
    (∫ s, atom s a * conj (atom s b) ∂(topBand D).law) =
      (Mellin.kernel (1-a) (1-b) : ℂ) ∧
    (∫ s, atom s a * atom s b ∂(topBand D).law) = 0 := by
  obtain ⟨hi,hj⟩ := mul_int (atom_meas a) (atom_meas b) (top_sq D ha) (top_sq D hb)
  refine ⟨hj,(topBand D).eval (by fun_prop) hj ?_ (mixed_modes D ha hb),?_⟩
  · intro n t
    simp only [topBand,map_mul,atom_neg ha.1,atom_neg hb.1]
  · rw [← Complex.ofReal_zero]
    refine (topBand D).eval (by fun_prop) hi ?_ (same_modes D ha hb)
    intro n t
    simp only [topBand,map_mul,atom_neg ha.1,atom_neg hb.1]

theorem top_all {y w : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    Integrable (fun s => atom s (1-y)*conj (atom s (1-w))) (topBand D).law ∧
    (∫ s, atom s (1-y)*conj (atom s (1-w)) ∂(topBand D).law) =
      (Mellin.kernel y w : ℂ) ∧
    (∫ s, atom s (1-y)*atom s (1-w) ∂(topBand D).law) = 0 := by
  rcases hy.2.eq_or_lt with h|h
  · subst y; simp [atom,wave_zero,Mellin.kernel,ent]
  rcases hw.2.eq_or_lt with hh|hh
  · subst w; simp [atom,wave_zero,Mellin.kernel,ent]
  have ha : 1-y ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.2 h,sub_le_self _ hy.1⟩
  have hb : 1-w ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.2 hh,sub_le_self _ hw.1⟩
  simpa only [sub_sub_cancel] using top_integrals D ha hb

theorem bottom_all {x v : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1) :
    Integrable (fun t : Rear => wave t.val (1-x)*conj (wave t.val (1-v))) (bottomBand D).law ∧
    (∫ t, wave t.val (1-x)*conj (wave t.val (1-v)) ∂(bottomBand D).law) =
      (((1-x*v)⁻¹:ℝ):ℂ) := by
  have ha : 1-x ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.2 hx.2,sub_le_self _ hx.1⟩
  have hb : 1-v ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.2 hv.2,sub_le_self _ hv.1⟩
  have hi := (mul_int (wave_meas _) (wave_meas _) (bottom_sq D ha) (bottom_sq D hb)).2
  have hs := side_modes D ha hb
  rw [show 1-x+(1-v)-(1-x)*(1-v)=1-x*v by ring] at hs
  refine ⟨hi,(bottomBand D).eval (by fun_prop) hi ?_ hs⟩
  intro n t
  simp only [bottomBand,tail,map_mul,wave_neg ha.1,wave_neg hb.1]

def frame : Mellin.Frame where
  σ := (topBand D).law
  τ := (bottomBand D).law
  front hy hw := ⟨(top_all D hy hw).1,(top_all D hy hw).2.1⟩
  cancel hy hw := (top_all D hy hw).2.2
  rear := bottom_all D

end ThreeSat.Spectrum

