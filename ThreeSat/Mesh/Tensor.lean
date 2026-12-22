module
public import ThreeSat.Mesh.Envelope
import all ThreeSat.Mesh.Envelope
public import ThreeSat.Mellin.Transform
import all ThreeSat.Mellin.Transform
@[expose] public section


/-! Composition of the two rules. All the error estimates are in
terms of scalar masses of retained samples. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mesh

open ThreeSat.Spectrum ThreeSat.Mellin

theorem Tested.scale {D a e c : ℝ} {f : ℕ → ℝ → ℝ} (hf : Tested D f a e) (hc : 0 ≤ c) :
    Tested D (fun j t => c*f j t) (c*a) (c*e) := by
  obtain ⟨ε,h,hs,u,hu,he⟩ := hf.proof
  exact ⟨fun n => c*ε n,fun n => (h n).scale hc,(hs.mul_left c).congr_fun
    (fun _ => integral_const_mul _ _),c*u,mul_le_mul_of_nonneg_left hu hc,he.mul_left c⟩

def rowS (D : ℝ) (i : Pick) := Spectrum.root i.1 (abscissa D i.2)
def rowT (D : ℝ) (i : Pick) := Spectrum.tail i.1 (abscissa D i.2)
def s (A : Densities) (D : ℝ) := weightAt D (numerator A)
def t (A : Densities) (D : ℝ) := weightAt D (denominator A)
def kept (A : Densities) (D : ℝ) (F : Node → ℝ) (S T : Finset Pick) :=
  ∑ i ∈ S, ∑ k ∈ T, (s A D i*t A D k)*F (rowS D i,rowT D k)

theorem s_nn (D : ℝ) (hD : 0 < D) (A : Densities) (i : Pick) : 0 ≤ s A D i :=
  div_nonneg ((topBand A).pos _ _) hD.le
theorem t_nn (D : ℝ) (hD : 0 < D) (A : Densities) (i : Pick) : 0 ≤ t A D i :=
  div_nonneg ((bottomBand A).pos _ _) hD.le

variable {A : Densities} {D d a b e r : ℝ} {w v : ℕ → ℝ}
  {F : Node → ℝ} {Y : Rear → ℝ}

def capS (D : ℝ) (w : ℕ → ℝ) := weightAt D (blanket mode w)
def capT (D : ℝ) (v : ℕ → ℝ) := weightAt D (blanket id v)

structure Cover (A : Densities) (D : ℝ) (F : Node → ℝ) (Y : Rear → ℝ)
    (w v : ℕ → ℝ) (a b : ℝ) : Prop where
  left : ∀ i, 0 ≤ w i
  right : ∀ i, 0 ≤ v i
  major : ∀ i y, s A D i * F (rowS D i,y) ≤ capS D w i*Y y
  value : ∀ k x, Y (Spectrum.tail k x) = v k
  pos : ∀ y, 0 ≤ Y y
  sumL : HasSum (fun j => w j*mass (mode j)) a
  sumR : HasSum (fun j => v j*mass j) b
  mean : Mean (bottomBand A).law Y b

def loss (A : Densities) (D d a b e r : ℝ) (w v : ℕ → ℝ) (S T : Finset Pick) :=
  let u := ∑ i ∈ S, capS D w i
  let z := ∑ k ∈ T, capT D v k
  (a*(1+toll d D)-u)*b + u*(b*(1+toll d D)-z) + e + (∑ i ∈ S, s A D i)*r

theorem rear_prob (G : Frame) : IsProbabilityMeasure G.τ := by
  have hz : (0:ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have he := (G.rear hz hz).2
  have hh : G.τ.real Set.univ = 1 := by
    simpa [wave_one,integral_const,Complex.real_smul] using he
  rw [isProbabilityMeasure_iff]
  have hn : G.τ Set.univ ≠ ⊤ := by
    intro ht
    simp [Measure.real,ht] at hh
  simpa only [Measure.real,ENNReal.ofReal_toReal hn,ENNReal.ofReal_one] using
    congrArg ENNReal.ofReal hh

set_option maxHeartbeats 600000 in
theorem tensor_upper (h : Canonical A) (hd : 0 < d) (hu : d ≤ 9/20) (hD : 0 < D)
    (hc : Cover A D F Y w v a b)
    (hi : Integrable F (frame A).law)
    (hs : ∀ᵐ y ∂(bottomBand A).law,
      Tested D (fun j x => numerator A j x * F (Spectrum.root j x,y))
        (∫ z, F (z,y) ∂(topBand A).law) e)
    (ht : ∀ i, Tested D (fun j x => denominator A j x * F (rowS D i,Spectrum.tail j x))
        (∫ y, F (rowS D i,y) ∂(bottomBand A).law) r)
    (hj : ∀ i, Integrable (fun y => F (rowS D i,y)) (bottomBand A).law)
    (S T : Finset Pick) :
    ∫ z, F z ∂(frame A).law ≤ kept A D F S T + loss A D d a b e r w v S T := by
  let P := (topBand A).law
  let Q := (bottomBand A).law
  letI : IsProbabilityMeasure Q := rear_prob (frame A)
  let U := ∑ i ∈ S, capS D w i
  let V := ∑ k ∈ T, capT D v k
  let L := a*(1+toll d D)-U
  let R := b*(1+toll d D)-V
  let f (i : Pick) (y : Rear) := s A D i * F (rowS D i,y)
  have hii (i : Pick) : Integrable (f i) Q := (hj i).const_mul _
  have h₁ : ∫ z, F z ∂(frame A).law ≤
      ∫ y, (∑ i ∈ S, f i y)+L*Y y+e ∂Q := by
    rw [Mellin.Frame.law,integral_prod_symm _ hi]
    refine integral_mono_ae hi.integral_prod_right
      (((integrable_finset_sum S (fun i _ => hii i)).add
        (hc.mean.integrable.const_mul L)).add (integrable_const e)) ?_
    filter_upwards [hs] with y hy
    exact upper_single h hd hu hD hc.left hc.sumL hy S (hc.pos y) (fun i => hc.major i y)
  rw [integral_add (f:=fun y => (∑ i ∈ S, f i y)+L*Y y) ((integrable_finset_sum S (fun i _ => hii i)).add
    (hc.mean.integrable.const_mul L)) (integrable_const _),
    integral_add (integrable_finset_sum S (fun i _ => hii i)) (hc.mean.integrable.const_mul L),
    integral_finset_sum S (fun i _ => hii i),integral_const_mul,
    show (∫ y, Y y ∂Q) = b from hc.mean.eq,integral_const,measureReal_univ_eq_one,one_smul] at h₁
  have h₂ (i : Pick) :
      ∫ y, f i y ∂Q ≤ (∑ k ∈ T, (s A D i*t A D k)*F (rowS D i,rowT D k)) +
        capS D w i*R + s A D i*r := by
    have hh := (ht i).scale (s_nn D hD A i)
    simp_rw [mul_left_comm (s A D i) (denominator _ _ _)] at hh
    have hw := upper_single (ν:=id) (L:=capS D w i) h hd hu hD hc.right hc.sumR hh T
      (div_nonneg (mul_nonneg (hc.left i.1) (density_nn _ _)) hD.le :
        0 ≤ capS D w i) (fun k => by
        have hx := mul_le_mul_of_nonneg_left (hc.major i (rowT D k)) (t_nn D hD A k)
        unfold rowT at hx
        rw [hc.value] at hx
        convert hx using 1
        unfold t weightAt blanket
        simp only [id_eq,h.rows]; ring)
    unfold f
    rw [integral_const_mul]
    convert hw using 1
    unfold R V capT t rowT
    simp_rw [mul_left_comm (weightAt _ _ _) (s A D i),← mul_assoc]
    ring
  have h₃ := sum_le_sum (s:=S) (fun i _ => h₂ i)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul] at h₃
  change _ ≤ kept A D F S T + (L*b+U*R+e+(∑ i ∈ S, s A D i)*r)
  unfold kept U
  linarith only [h₁,h₃]

end ThreeSat.Mesh
