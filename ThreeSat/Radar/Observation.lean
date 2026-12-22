module
public import ThreeSat.Radar.Apply
import all ThreeSat.Radar.Apply
public import ThreeSat.Analytic.Cover
import all ThreeSat.Analytic.Cover
@[expose] public section


/-! Interpretation under a calibrated warning distribution.
Only the prescribed prior and its inverse moment enter the errors. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Euclid (Cap)

def zw (Y Z : Mat) (i j : ℕ) := T i j * (Y i j^2 - Z i j^2)
def reference (E : Experiment) (_i j : ℕ) := prior E j
def baseObs (E : Experiment) : Mat := zw (C E) (reference E)
def pair (A B : Chart) (k l : ℕ) := (colS (beam A k),colT (beam B l))
def root (A B : Chart) (k l : ℕ) := eta (beam A k)*eta (beam B l)
def noise (A B : Chart) (E : Experiment) (k l : ℕ) :=
  U A B (baseObs E) k l - root A B k l * linear E.warning (pair A B k l)

variable {E : Experiment} {P : Process} {A B : Chart}

theorem atom_mean (h : E.Calibrated) (i j : ℕ) :
    Mean E.warning.law (fun p => input true left i (X p) * input false right j (x p))
      (baseObs E i j) := by
  have hh := ((E.warning.c_mean (n i) (l j)).sub (E.warning.c_mean 1 (l j))).scale (T i j)
  simp only [Experiment.warning_c,h (l j)] at hh
  refine hh.congr ?_
  intro p
  simp only [input,T,Packet.base,if_true,Bool.false_eq_true,if_false,mixed,n,l,pow_one]
  ring

theorem model_mean (h : E.Calibrated) (A B : Chart) (k l : ℕ) :
    Mean E.warning.law
      (fun p => (model true left (beam A k) (X p) * model false right (beam B l) (x p)).re)
      (U A B (baseObs E) k l) := by
  refine (Mean.finite_sum (range left.size) (fun i _ =>
    Mean.finite_sum (range right.size) (fun j _ =>
      (atom_mean h i j).scale (gain (beam A k) (beam B l) i j)))).congr ?_
  intro p
  simp only [model,sum_mul_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [gain,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]; ring

theorem actual_mean (E : Experiment) (A B : Chart) (k l : ℕ) :
    Mean E.warning.law (fun p => (atS (beam A k) (X p)*atT (beam B l) (x p)).re)
      (root A B k l * linear E.warning (pair A B k l)) := by
  let s := colS (beam A k)
  let t := colT (beam B l)
  have he := signal_int E.warning s t
  have hw : Mean E.warning.law (fun p => (signal s t p).re) (osc E.warning s t).re := by
    rw [osc_eq]
    exact ⟨he.re,integral_re he⟩
  refine (hw.scale (root A B k l)).congr ?_
  intro p
  simp only [signal,s,t,atS,atT,post,pre,root,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]; ring

theorem noise_bound [P.data.Bounds] (ha : Valid true A) (hb : Valid false B)
    (h : E.Calibrated) (hp : E.prior = P.data.ν) : Cap A.size B.size (noise A B E) (24/10^9) := by
  obtain ⟨v,hv,hu⟩ := (show Budget E.warning 2 ((14/3)*(14/3)) from
    (Budget.first hp).product (Budget.first hp))
  have hg : Mean E.warning.law tolerance
      (9/10^9*Coordinate.inv E.warning + 5/10^10*v) :=
    ((Mean.of_int E.warning.finite).scale _).add (hv.scale _)
  refine (Euclid.averaged (f:=residual A B) (fun i _ j _ =>
    (model_mean h A B i j).sub (actual_mean E A B i j)) hg (pointwise ha hb)).mono ?_
  linarith only [hu,inv_cap hp]

end ThreeSat.Radar
