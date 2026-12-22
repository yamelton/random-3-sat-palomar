module
public import ThreeSat.Analytic.Divide
import all ThreeSat.Analytic.Divide
@[expose] public section


/-! The two one-dimensional sampling estimates for an exponential gap.
Only the equality at exponent one is needed to remove the pole. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

open ThreeSat.Spectrum

def east (j : ℕ) (t : Rear) : Motion :=
  ⟨(Spectrum.root j 0).val,t.val,1,0,(Spectrum.root j 0).property,t.property,by norm_num,by norm_num⟩
def north (s : Front) (k : ℕ) : Motion :=
  ⟨s.val,(Spectrum.tail k 0).val,0,1,s.property,(Spectrum.tail k 0).property,by norm_num,by norm_num⟩

theorem east_val (E : Experiment) (r : ℝ≥0) (j : ℕ) (t : Rear) (x : ℝ) :
    (east j t).value E r x = level E r (Spectrum.root j x) t := by
  have he : (east j t).A x = (Spectrum.root j x).val := by
    apply Complex.ext <;> simp [Motion.A,east,Spectrum.root,Spectrum.node]
  have hw : (east j t).B x = t.val := by simp [Motion.B,east]
  rw [Motion.val_eq]
  simp only [Motion.M,Motion.f,level,out,character,he,hw]

theorem north_val (E : Experiment) (r : ℝ≥0) (s : Front) (k : ℕ) (x : ℝ) :
    (north s k).value E r x = level E r s (Spectrum.tail k x) := by
  have he : (north s k).A x = s.val := by simp [Motion.A,north]
  have hw : (north s k).B x = (Spectrum.tail k x).val := by
    apply Complex.ext <;> simp [Motion.B,north,Spectrum.tail,Spectrum.node]
  rw [Motion.val_eq]
  simp only [Motion.M,Motion.f,level,out,character,he,hw]

structure Match (E D : Experiment) (r : ℝ≥0) : Prop where
  left : Safe E r
  right : Safe D r
  unit : ∀ t, out E unit t = out D unit t

namespace Match
variable {E D : Experiment} {r : ℝ≥0} (h : Match E D r)

theorem of_prior (hc : E.Calibrated) (hd : D.Calibrated)
    (hp : E.prior = D.prior) (hs : Safe E r) : Match E D r :=
  ⟨hs,hs.same hp.symm,unit_eq hc hd hp⟩

include h

theorem top (j : ℕ) (t : Rear) :
    Test width (fun x => liftAt E D r (Spectrum.root j x,t)) (divisor j) 200000 := by
  refine quotient_test (f:=(east j t).cost E D r) ?_ (Motion.cost_diff _ _ _ _)
    (fun z hz => Motion.cost_bound _ h.left h.right hz) (fun x => ?_)
  · intro hj
    apply Motion.tangent
    subst j
    have hu : Spectrum.root 1 0 = Mellin.unit := by
      apply Subtype.ext; apply Complex.ext <;> norm_num [Spectrum.root,Mellin.unit,Spectrum.node]
    have he := east_val E r 1 t 0
    have hd := east_val D r 1 t 0
    simp only [Complex.ofReal_zero,hu,level,h.unit] at he hd
    exact he.trans hd.symm
  · simp only [Motion.cost,east_val,liftAt,residue,Mellin.gap,Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_sub]

theorem bottom (s : Front) (k : ℕ) :
    Test width (fun x => liftAt E D r (s,Spectrum.tail k x)) (fun _ => 1) 33000 := by
  have hh (z : ℂ) (hz : z ∈ strip width) :=
    (north s k).cost_bound h.left h.right hz
  refine ⟨_,Motion.cost_diff _ _ _ _,Growth.bound hh,fun x _ => ?_,
    fun u hu x => hh _ (line_mem hu.le x)⟩
  simp only [Motion.cost,north_val,liftAt,residue,Mellin.gap,Complex.ofReal_exp,
    Complex.ofReal_mul,Complex.ofReal_sub,mul_one]

theorem site_int (F : Frame) : Integrable (liftAt E D r) F.law :=
  (turn_mean F r h.unit).integrable

end Match
end ThreeSat.Analytic
