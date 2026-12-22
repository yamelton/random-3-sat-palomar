module
public import ThreeSat.Thin.Convolution
import all ThreeSat.Thin.Convolution
@[expose] public section


/-! Ordinary real derivatives, with a finite binomial formula for
the variation of each moment. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Upper

section

variable {t : ℝ}

theorem flip_deriv {z : ℝ → Array2} {d : Array2}
    (h : ∀ i j, HasDerivAt (fun t => z t i j) (d i j) t) (n l : ℕ) :
    HasDerivAt (fun t => Info.flip (z t) n l) (Info.flip d n l) t := by
  unfold Info.flip row
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  exact (h i j).const_mul _

def line (U V : Array2) (t : ℝ) : Array2 := fun i j => (1-t)*U i j + t*V i j

theorem line_deriv (U V : Array2) (i j : ℕ) :
    HasDerivAt (fun s => Info.flip (line U V s) i j) (Info.flip V i j - Info.flip U i j) t := by
  rw [show Info.flip V i j - Info.flip U i j = Info.flip (fun i j => V i j - U i j) i j by
    simp [Info.flip,row,mul_sub,sum_sub_distrib]]
  apply flip_deriv
  intro m n
  convert! (((hasDerivAt_id' t).const_sub 1).mul_const (U m n)).add
    ((hasDerivAt_id' t).mul_const (V m n)) using 1
  ring

def phi (r : ℝ) (U V : Array2) (n l : ℕ) (s : ℝ) :=
  Info.flip (poissonFlip r (line U V s)) n l

theorem phi_deriv (r : ℝ) (U V : Array2) (n l : ℕ) :
    HasDerivAt (phi r U V n l)
      (r*(conv (poissonFlip r (line U V t)) V n l -
        conv (poissonFlip r (line U V t)) U n l)) t := by
  let M := poissonFlip r (line U V t)
  let d : Array2 := fun i j => M i j * (r*(Info.flip V i j - Info.flip U i j))
  have hd (i j : ℕ) :
      HasDerivAt (fun s => poissonFlip r (line U V s) i j) (d i j) t :=
    (((line_deriv U V i j).sub_const 1).const_mul r).exp
  have he : r*(conv M V n l - conv M U n l) = Info.flip d n l := by
    simp only [conv,d,Info.flip,row,mul_sub,sum_sub_distrib,mul_sum]
    simp only [mul_left_comm,mul_comm]
  rw [he]
  exact flip_deriv (z := fun s => poissonFlip r (line U V s)) hd n l

end

def hard (E : Experiment) := path E (left_mem_Icc.mpr zero_le_one)

theorem line_path (E : Experiment) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    line (hard E).c E.c t = (path E ht).c := by
  funext n l
  unfold line hard
  cases n
  · rw [Experiment.c_zero,Experiment.c_zero,Experiment.c_zero,path_b,path_b]
    ring
  · rw [path_c,path_c]
    ring

def value (r : ℝ≥0) (E : Experiment) (i l : ℕ) (t : ℝ) :=
  phi r (hard E).c E.c 1 l t - phi r (hard E).c E.c (i+2) l t

theorem value_eq (r : ℝ≥0) (E : Experiment) (i l : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    value r E i l t = ((path E ht).sign r).deficit i l := by
  simp only [value,phi,line_path E ht,Experiment.deficit,Experiment.sign_c]

theorem value_start (r : ℝ≥0) {E : Experiment} (h : E.Calibrated) (i l : ℕ) :
    value r E i l 0 = 0 := by
  have hh := path_cal h (left_mem_Icc.mpr zero_le_one)
  rw [value_eq _ _ _ _ (left_mem_Icc.mpr zero_le_one)]
  exact no_deficit (hh.sign r) ((path_hard E).sign hh r) _ _

theorem value_end (r : ℝ≥0) (E : Experiment) (i l : ℕ) :
    value r E i l 1 = (E.sign r).deficit i l := by
  rw [value_eq _ _ _ _ (right_mem_Icc.mpr zero_le_one)]
  simp only [Experiment.deficit,Experiment.sign_c,path_end]


theorem phi_mean (r : ℝ≥0) (E : Experiment) (n l : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Mean ((path E ht).sign r).law
      (fun p => (r:ℝ)*(addOne E.c n l p - addOne (hard E).c n l p))
      (deriv (phi r (hard E).c E.c n l) t) := by
  let Ω := (path E ht).sign r
  have he : poissonFlip r (line (hard E).c E.c t) = Info.flip Ω.c := by
    funext a b
    rw [line_path E ht,show Ω = _ from rfl,Experiment.sign_flip]
    rfl
  rw [(phi_deriv _ _ _ _ _).deriv,he]
  exact ((conv_mean Ω E n l).sub (conv_mean Ω (hard E) n l)).scale _

theorem value_deriv (r : ℝ≥0) (E : Experiment) (i l : ℕ) (t : ℝ) :
    HasDerivAt (value r E i l) (deriv (value r E i l) t) t :=
  ((phi_deriv _ _ _ _ _).sub (phi_deriv _ _ _ _ _)).differentiableAt.hasDerivAt

theorem value_mean (r : ℝ≥0) {E : Experiment} (h : E.Calibrated) {i l N L : ℕ}
    (hi : i < N) (hl : l < L) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Mean ((path E ht).sign r).law (fun p => (r:ℝ)*kernel N L E.deficit i l p)
      (deriv (value r E i l) t) := by
  have hz (k : ℕ) : (hard E).c 0 k = E.c 0 k := by
    rw [Experiment.c_zero,hard,path_b,Experiment.c_zero]
  have ho (k : ℕ) : (hard E).c 1 k = E.c 1 k := by
    rw [hard,path_cal h,h,path_b]
  have hd (j k : ℕ) : (hard E).c (j+2) k - E.c (j+2) k = E.deficit j k := by
    rw [hard,path_c,Experiment.deficit,h]; ring
  refine ((phi_mean r E 1 l ht).sub (phi_mean r E (i+2) l ht)).congr ?_ ?_
  · intro p
    have hs := shifted hi hl _ _ hz ho p
    simp_rw [hd] at hs
    rw [same _ _ hz ho,← hs]
    ring
  · exact ((phi_deriv _ _ _ 1 l).differentiableAt.hasDerivAt.sub
      (phi_deriv _ _ _ (i+2) l).differentiableAt.hasDerivAt).deriv.symm

end ThreeSat.Thin
