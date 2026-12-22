module
public import ThreeSat.Profile.Equal
import all ThreeSat.Profile.Equal
@[expose] public section


/-! A common formula on real arguments for the two analytic
approximations and the integer comparison. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Profile

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Polarized


def jointValue (s A B : ℝ) (j : ℕ) :=
  20 * normal s A B j + 11 * shared s (√(A*B)) j

def sample (j : ℕ) (A B : ℝ) :=
  (28*jointValue 1 A B j + 69*jointValue (11/20) A B j + 3*jointValue 0 A B j)/30

theorem single (p : Pair) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (j : ℕ) :
    jointValue s p.1 p.2 j =
      20*row (U p) (W p) (1-s) j +
      11*row (U (balance p)) (W (balance p)) (1-s) j := by
  unfold U W
  rw [normal_eq hs p.1.2 p.2.2,normal_eq hs (balance p).1.2 (balance p).2.2]
  change _ = _ + 11*normal s (center p).val (center p).val j
  rw [shared_eq hs (center p).2]
  rfl

theorem sample_eq (p : Pair) (j : ℕ) : sample j p.1 p.2 = Polarized.test j p := by
  rw [sample,single p (by constructor <;> norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1),
    single p (by constructor <;> norm_num : (11/20:ℝ) ∈ Icc (0:ℝ) 1),
    single p (by constructor <;> norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1),
    sub_zero,sub_self,show (1:ℝ)-11/20=9/20 by norm_num,Polarized.test,Polarized.mix,target,target]
  ring

theorem sample_bound {A B : ℝ} (ha : A ∈ Ioc (0:ℝ) 1) (hb : B ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    sample j A B ≤ 104 := by
  have he := sample_eq ((⟨A,ha⟩,⟨B,hb⟩) : Pair) j
  exact he.le.trans (test_mem _ _).2

theorem sample_test {f : ℝ → ℝ → ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, OpenTest (f s) (20*3+11*3)) :
    OpenTest (fun x => (28*f 1 x + 69*f (11/20) x + 3*f 0 x)/30) 310 := by
  have he := ((((h 1 ⟨zero_le_one,le_rfl⟩).scale (by norm_num : (0:ℝ) < 28)).add
    ((h (11/20) (by constructor <;> norm_num)).scale (by norm_num : (0:ℝ) < 69))).add
      ((h 0 ⟨le_rfl,zero_le_one⟩).scale (by norm_num : (0:ℝ) < 3))).scale
        (by norm_num : (0:ℝ) < 1/30)
  exact (he.mono (by norm_num : (1/30:ℝ)*_ ≤ 310)).congr (fun _ _ => by ring)

theorem sample_left (j : ℕ) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    OpenTest (fun x => sample j x y) 310 := by
  refine sample_test (f:=fun s x => jointValue s x y j) fun s hs => ?_
  have hi := ((regular_left hs hy j).scale (by norm_num : (0:ℝ) < 20)).add
    ((rescale hy (shared_test hs j)).scale (by norm_num : (0:ℝ) < 11))
  exact hi.congr (by intro x _; dsimp only [jointValue]; rw [mul_comm x y])

theorem sample_right (j : ℕ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    OpenTest (sample j x) 310 := by
  refine sample_test (f:=fun s y => jointValue s x y j) fun s hs => ?_
  exact ((regular_right hs hx j).scale (by norm_num : (0:ℝ) < 20)).add
    ((rescale hx (shared_test hs j)).scale (by norm_num : (0:ℝ) < 11))

theorem sample_estimate {P : Process}
    (hc : Reference.Accurate P.data.μ coarse (22/10^11)) (j : ℕ) :
    (∫ p, Polarized.test j p ∂P.data.law) ≤ twice coarse (sample j)+1/10^6 := by
  have hi : Integrable (fun p : Pair => sample j p.1 p.2) P.data.law := by
    simp_rw [sample_eq]; exact (test_mean P j).integrable
  have he := Hardy.two coarse_good hc hi (fun _ => sample_left j) (fun _ => sample_right j)
  simp_rw [sample_eq] at he
  exact (sub_le_iff_le_add'.mp ((abs_le.mp he).2.trans (by norm_num :
    (22/10^11:ℝ)*310+22/10^11*310 ≤ 1/10^6)))

end
end ThreeSat.Profile
