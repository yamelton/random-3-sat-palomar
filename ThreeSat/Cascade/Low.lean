module
public import ThreeSat.Cascade.After
import all ThreeSat.Cascade.After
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


variable {E : Experiment} {G : Limit.Grid} {b : Band} {A : Chart} {t : Forms}
    {x y : ℕ}

theorem diagonal (w : Limit.Good E G) (hx : x < left.size*first) :
    diagD G x ∈ Ioc (0:ℝ) (68/100) := by
  obtain ⟨_,ha,hb,_⟩ := w.at (first_x hx) ((first_y x).trans_le enough)
  exact ⟨ha,hb⟩

theorem entry_perturb (w : Limit.Good E G) (b : Band)
    (hx : x < left.size*first) (hy : y < left.size*first)
    {J L : Mat} (h : |J x y-L x y| ≤ tolerance) :
    |core G b J x y - core G b L x y| ≤ 13 * (68/100*(68/100))*tolerance := by
  unfold core partJ
  rw [sub_sub_sub_cancel_left,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_sub_comm (L x y),
    abs_mul,abs_of_pos max_pos,abs_of_pos (diagonal w hx).1,abs_of_pos (diagonal w hy).1,
    ← mul_assoc]
  exact mul_le_mul (mul_le_mul max_le (mul_le_mul (diagonal w hx).2 (diagonal w hy).2
    (diagonal w hy).1.le (by norm_num)) (mul_nonneg (diagonal w hx).1.le (diagonal w hy).1.le)
    (by norm_num)) h (abs_nonneg _) (by norm_num)

theorem low_good (a : Valid true A) (hr : b.r ≤ A.size)
    (w : Limit.Good E G) (h : lowCheck A left right G b t = true) :
    Good (left.size*first) (core G b (reducedEntry A t b.r)) := by
  have hn : left.size*first ≤ 1000 := by
    have := (shape_ok form_left).2.1
    unfold first; omega
  apply verify_matrix hn h
  intro x hx y hy
  let J := approximation A t b.r left.size
  have he := entry_perturb (J:=reducedEntry A t b.r) (L:=fun i j => lift (J i j) (S^2))
    w b hx hy (approximation_error t a.shape hr hx hy)
  have hw := round_norm (numLow G b J (hvec left right G) x y) baseLow_pos
  rw [numLow_eq G b J hx hy] at hw
  refine (abs_sub_le _ _ _).trans ((add_le_add he hw).trans ?_)
  norm_num [tolerance,S,Linear.norm]

theorem core_quad (G : Limit.Grid) (b : Band) (J : Mat) (n : ℕ) (d : Linear.Vec) :
    quad n (core G b J) d =
    (1-b.ε)*len n d+b.θ'*(∑ i ∈ range n, face G i*d i)^2 -
    maxRate * quad n J (fun i => diagD G i*d i) := by
  unfold core
  rw [quad_sub,quad_add,quad_eye,quad_mul,quad_rank,quad_mul]
  have hw : quad n (partJ G J) d = quad n J (fun i => diagD G i*d i) := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold partJ; ring
  rw [hw]

end ThreeSat.Cascade
