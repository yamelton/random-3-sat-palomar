module
public import ThreeSat.Extremum.Mix
import all ThreeSat.Extremum.Mix
@[expose] public section


/-! First variation with the normalization of the two signs made explicit. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


open ThreeSat.Upper

section

variable {E D Ω U V : Experiment} {z : ℝ → Array2} {r : ℝ≥0} {t : ℝ}

theorem flip_diff (i j : ℕ) (u v : Array2) (c : ℝ) :
    Info.flip (fun i j => c * (u i j - v i j)) i j =
      c * (Info.flip u i j - Info.flip v i j) := by
  simp only [Info.flip,row,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm]

theorem flip_action (U V : Experiment) (r : ℝ≥0)
    (hz : ∀ i j, HasDerivAt (fun s => z s i j) (2 * (U.c i j - V.c i j)) t)
    (he : poissonFlip r (z t) = Info.flip Ω.c) (n l : ℕ) :
    HasDerivAt (fun s => Info.flip (poissonFlip r (z s)) n l)
      (2*(r:ℝ)*(conv (Info.flip Ω.c) U.c n l - conv (Info.flip Ω.c) V.c n l)) t := by
  let d : Array2 := fun i j => 2*(r:ℝ)*(Info.flip Ω.c i j * Info.flip U.c i j -
    Info.flip Ω.c i j * Info.flip V.c i j)
  have hh (i j : ℕ) :
      HasDerivAt (fun s => poissonFlip r (z s) i j) (d i j) t := by
    have hu := Thin.flip_deriv (z := z) (d := fun i j => 2*(U.c i j-V.c i j)) hz i j
    rw [flip_diff] at hu
    convert! ((hu.sub_const 1).const_mul (r:ℝ)).exp using 1
    unfold d
    rw [← he,poissonFlip]
    ring
  have hw := Thin.flip_deriv (z := fun s => poissonFlip r (z s)) hh n l
  unfold d at hw
  rw [flip_diff] at hw
  exact hw

def shape (E D : Experiment) (r : ℝ≥0) (n l : ℕ) (s : ℝ) :=
  Info.flip (poissonFlip r (rowPath E D s)) n l

def track (E D : Experiment) (r : ℝ≥0) (m : Index) (s : ℝ) :=
  shape E D r 1 m.2 s - shape E D r (m.1+2) m.2 s

theorem track_eq (E D : Experiment) (r : ℝ≥0) (m : Index) (ht : t ∈ Icc (0:ℝ) 1) :
    track E D r m t = ((blend E D ht).field r).deficit m.1 m.2 := by
  simp only [track,shape,rowPath_eq E D ht,Experiment.deficit,Experiment.field,Experiment.sign_c]

theorem shape_deriv (E D : Experiment) (r : ℝ≥0) (i j : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    let A := blend E D ht
    let M := Info.flip (A.field r).c
    HasDerivAt (shape E D r i j)
      (2*(r:ℝ)*(conv M (A.product D).c i j - conv M (A.product E).c i j)) t := by
  apply flip_action (z := rowPath E D) _ _ _ (rowPath_deriv _ _ ht)
  funext n l
  rw [rowPath_eq E D ht,Experiment.field,Experiment.sign_flip]
  rfl

theorem track_deriv (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (r : ℝ≥0) (m : Index) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (track E D r m)
      (-(2*(r:ℝ)) * push ((blend E D ht).field r) (input E D (blend E D ht)) m) t := by
  let A := blend E D ht
  let W := A.field r
  let U := A.product D
  let V := A.product E
  have hz (k : ℕ) : U.c 0 k = V.c 0 k := by
    unfold U V
    rw [Experiment.product_c,Experiment.product_c,E.c_zero,D.c_zero,Experiment.b,Experiment.b,hp]
  have ho (k : ℕ) : U.c 1 k = V.c 1 k := by
    simp only [U,V,Experiment.product_c,h k,d k,Experiment.b,hp]
  have he (j k : ℕ) : U.c (j+2) k - V.c (j+2) k = input E D A (j,k) := by
    simp only [U,V,Experiment.product_c,input,turn,mul_sub]
  have hh (i : ℕ) := (conv_mean W U i m.2).sub (conv_mean W V i m.2)
  have hw := ((hh 1).scale (2*(r:ℝ))).sub ((hh (m.1+2)).scale (2*(r:ℝ)))
  have hb := (push_mean W (input E D A) m).scale (-(2*(r:ℝ)))
  convert! (shape_deriv E D r 1 m.2 ht).sub (shape_deriv E D r (m.1+2) m.2 ht) using 1
  refine hb.eq.symm.trans (Eq.trans ?_ hw.eq)
  apply integral_congr_ae
  filter_upwards with p
  have hs := shifted (Nat.lt_succ_self m.1) (Nat.lt_succ_self m.2) U.c V.c hz ho p
  simp_rw [he] at hs
  rw [same U.c V.c hz ho,← hs]
  ring

end
end ThreeSat.Extremum
