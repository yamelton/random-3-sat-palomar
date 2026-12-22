module
public import ThreeSat.Mesh.Finite
import all ThreeSat.Mesh.Finite
@[expose] public section


/-! The exact integral of a majorant and finite truncation by the
mass of that same majorant. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mesh

open ThreeSat.Spectrum

variable {A : Densities} {D d a b : ℝ} {w : ℕ → ℝ} {ν : ℕ → ℕ}

theorem Rule.scale {f : ℝ → ℝ} (h : Rule D f a) (hb : 0 ≤ b) :
    Rule D (fun t => b*f t) (b*a) := by
  refine ⟨h.ints.const_mul b,?_,?_⟩
  · simpa only [mul_div_assoc] using h.sums.mul_left b
  simp only [mesh,mul_div_assoc,tsum_mul_left,integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left h.close hb

def blanket (ν : ℕ → ℕ) (w : ℕ → ℝ) (n : ℕ) (x : ℝ) := w n * density (ν n) x

theorem blanket_sum (h : Canonical A) (hd : 0 < d) (hu : d ≤ 9/20) (hD : 0 < D)
    (hw : ∀ n, 0 ≤ w n) (hs : HasSum (fun n => w n*mass (ν n)) a) :
    Tested D (blanket ν w) a (a*toll d D) := by
  refine ⟨fun n => w n*(toll d D * mass (ν n)),
    fun n => (h.unit_rule hd hu hD _).scale (hw n),hs.congr_fun (fun n => ?_),
    _,le_rfl,(hs.mul_right _).congr_fun fun n => by ring⟩
  exact ((h.total (ν n)).scale (w n)).eq

def weightAt (D : ℝ) (f : ℕ → ℝ → ℝ) (i : Pick) := f i.1 (abscissa D i.2) / D

theorem weighted (D : ℝ) (f g : ℕ → ℝ → ℝ) (S : Finset Pick) :
    partialSum D (fun n x => f n x*g n x) S =
      ∑ i ∈ S, weightAt D f i * g i.1 (abscissa D i.2) :=
  sum_congr rfl fun _ _ => by unfold weightAt sample; ring

theorem blanket_weight (D : ℝ) (ν : ℕ → ℕ) (w : ℕ → ℝ) (b : ℝ) (S : Finset Pick) :
    partialSum D (blanket ν (fun n => w n*b)) S =
      (∑ i ∈ S, weightAt D (blanket ν w) i)*b := by
  unfold partialSum
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by unfold sample weightAt blanket; ring

theorem upper_single {p F : ℕ → ℝ → ℝ} {e : ℝ}
    (h : Canonical A) (hd : 0 < d) (hu : d ≤ 9/20) (hD : 0 < D)
    (hw : ∀ n, 0 ≤ w n) (hs : HasSum (fun n => w n*mass (ν n)) a)
    (hf : Tested D (fun j t => p j t * F j t) b e)
    (S : Finset Pick) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ i, weightAt D p i * F i.1 (abscissa D i.2) ≤ weightAt D (blanket ν w) i * L) :
    b ≤ ∑ i ∈ S, weightAt D p i * F i.1 (abscissa D i.2) +
      (a*(1+toll d D)-(∑ i ∈ S, weightAt D (blanket ν w) i))*L + e := by
  have ha := blanket_sum (ν:=ν) (w:=fun n => w n*L) h hd hu hD (fun n => mul_nonneg (hw n) hL)
    ((hs.mul_right L).congr_fun fun _ => by ring)
  have he := hf.upper ha (fun i => by
    convert hp i using 1 <;> simp only [weightAt,sample,blanket] <;> ring) S
  rw [blanket_weight,weighted] at he
  linarith only [he]

theorem partial_excess (h : Canonical A) (hd : 0 < d) (hu : d ≤ 9/20) (hD : 0 < D)
    (hw : ∀ n, 0 ≤ w n) (hs : HasSum (fun n => w n*mass (ν n)) a) (S : Finset Pick) :
    ∑ i ∈ S, weightAt D (blanket ν w) i ≤ a*(1+toll d D) := by
  rw [mul_add,mul_one]
  exact (blanket_sum h hd hu hD hw hs).lower
    (fun i => div_nonneg (mul_nonneg (hw _) (density_nn _ _)) hD.le) S

end ThreeSat.Mesh
