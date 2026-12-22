module
public import ThreeSat.Cascade.Scale
import all ThreeSat.Cascade.Scale
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind


open ThreeSat.Limit (atRate atH sizeD center)


def tailEnergy (G : Limit.Grid) :=
  Euclid.energy left.size (right.size-first) (strip (weight G))

theorem tail_energy (G : Limit.Grid) :
    tailEnergy G = (remainder left right G:ℝ)/(R*fDen:ℤ)^2 := by
  simp only [tailEnergy,Euclid.energy,Euclid.total,strip,weight_eval,
    remainder,Radar.total_eq,lift,Int.cast_sum,Int.cast_pow,div_pow,sum_div]

theorem angle_le {G : Limit.Grid} {b : Band} (h : angle left right G b = true) :
    b.θ'*b.θ*tailEnergy G ≤ (b.θ-b.θ')*(b.reserve-b.ε) := by
  have he : (b.theta1:ℝ)*b.theta*(remainder left right G:ℝ) ≤
      ((b.theta:ℝ)-b.theta1)*((b.res:ℝ)-b.eps)*(R*fDen:ℤ)^2 := by
    exact_mod_cast of_decide_eq_true h
  rw [tail_energy]
  unfold Band.θ Band.θ' Band.ε Band.reserve atRate lift
  have hw : (0:ℝ) < ↑(R*fDen) := by rw [Int.cast_mul]; exact mul_pos Rpos fDen_pos
  have hs := scale_pos
  field_simp
  linarith only [he]

theorem large_cauchy (G : Limit.Grid) (d : Mat) :
    largeDot (scaleD G d)^2 ≤ tailEnergy G * massLarge d := by
  have he : largeDot (scaleD G d) = Euclid.dot left.size (right.size-first)
      (strip (weight G)) (strip d) := by
    simp only [largeDot,Euclid.dot,strip,weight,scaleD,mul_assoc]
  rw [he]; exact Euclid.Cauchy ..

theorem angle_scalar {a b x y v : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b)
    (hy : a*b*y^2 ≤ (b-a)*v) (hv : 0 ≤ v) :
    a*x^2 ≤ b*(x+y)^2+v := by
  rcases h.eq_or_lt with he|he
  · subst b
    rw [sub_self,zero_mul] at hy
    have hz : y=0 := by
      have hh := nonpos_of_mul_nonpos_right hy (mul_pos ha ha)
      exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
    rw [hz,add_zero]
    exact le_add_of_nonneg_right hv
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [hy,sq_nonneg ((b-a)*x+b*y)]

theorem angle_cost {G : Limit.Grid} {b : Band}
    (h : angle left right G b = true) (hc : Config b) (d : Mat) :
    b.θ'*smallDot (scaleD G d)^2 ≤
      b.θ*dotF (scaleD G d)^2 + (b.reserve-b.ε)*massLarge d := by
  rw [dot_split]
  have hw : 0 ≤ massLarge d := Euclid.nn ..
  refine angle_scalar hc.theta' hc.theta hc.le ?_ (mul_nonneg (sub_nonneg.mpr hc.step.le) hw)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (large_cauchy G d) (mul_pos hc.theta' hc.theta).le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (angle_le h) hw)

end ThreeSat.Cascade

