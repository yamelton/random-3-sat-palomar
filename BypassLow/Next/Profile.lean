module
public import BypassLow.Next.Form
import all BypassLow.Next.Form
public import BypassLow.Next.Integer
import all BypassLow.Next.Integer
public import ThreeSat.Profile.Cost
import all ThreeSat.Profile.Cost
@[expose] public section


/-! The analytic sample and the integer test have the same outer weights.
The original ratios are evaluated at the new integer parameters 17, 10 and 0. -/
open Set Filter Finset MeasureTheory Real ThreeSat
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace BypassNext.Profile
open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation ThreeSat.Stability Metric
open ThreeSat.Hardy ThreeSat.Reference
open ThreeSat.Polarized (row balance)
open ThreeSat.Profile (normal shared normal_eq shared_eq regular_left regular_right
  shared_test rescale newton unitCost positive precision normal_upper shared_upper upper_rule)

def jointValue (s A B : ℝ) (j : ℕ) :=
  338 * normal s A B j + 171 * shared s (√(A*B)) j

def sample (j : ℕ) (A B : ℝ) :=
  (528*jointValue (17/20) A B j + 462*jointValue (10/20) A B j + 10*jointValue 0 A B j)/480

theorem single (p : Pair) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (j : ℕ) :
    jointValue s p.1 p.2 j =
      338*row (U p) (W p) (1-s) j +
      171*row (U (balance p)) (W (balance p)) (1-s) j := by
  unfold U W
  rw [normal_eq hs p.1.2 p.2.2,normal_eq hs (balance p).1.2 (balance p).2.2]
  change _ = _ + 171*normal s (Polarized.center p).val (Polarized.center p).val j
  rw [shared_eq hs (Polarized.center p).2]
  rfl

theorem sample_eq (p : Pair) (j : ℕ) : sample j p.1 p.2 = BypassNext.test j p := by
  rw [sample,single p (by constructor <;> norm_num : (17/20:ℝ) ∈ Icc (0:ℝ) 1),
    single p (by constructor <;> norm_num : (10/20:ℝ) ∈ Icc (0:ℝ) 1),
    single p (by constructor <;> norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1),
    sub_zero,show (1:ℝ)-17/20=3/20 by norm_num,
    show (1:ℝ)-10/20=1/2 by norm_num,BypassNext.test,BypassNext.mix,target,target]
  ring

theorem sample_bound {A B : ℝ} (ha : A ∈ Ioc (0:ℝ) 1) (hb : B ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    sample j A B ≤ 1061 := by
  have he := sample_eq ((⟨A,ha⟩,⟨B,hb⟩) : Pair) j
  exact he.le.trans (test_mem _ _).2

theorem sample_test {f : ℝ → ℝ → ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, OpenTest (f s) (338*3+171*3)) :
    OpenTest (fun x => (528*f (17/20) x + 462*f (10/20) x + 10*f 0 x)/480) 3182 := by
  have he := ((((h (17/20) (by constructor <;> norm_num)).scale (by norm_num : (0:ℝ) < 528)).add
    ((h (10/20) (by constructor <;> norm_num)).scale (by norm_num : (0:ℝ) < 462))).add
      ((h 0 ⟨le_rfl,zero_le_one⟩).scale (by norm_num : (0:ℝ) < 10))).scale
        (by norm_num : (0:ℝ) < 1/480)
  exact (he.mono (by norm_num : (1/480:ℝ)*_ ≤ 3182)).congr (fun _ _ => by ring)

theorem sample_left (j : ℕ) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    OpenTest (fun x => sample j x y) 3182 := by
  refine sample_test (f:=fun s x => jointValue s x y j) fun s hs => ?_
  have hi := ((regular_left hs hy j).scale (by norm_num : (0:ℝ) < 338)).add
    ((rescale hy (shared_test hs j)).scale (by norm_num : (0:ℝ) < 171))
  exact hi.congr (by intro x _; dsimp only [jointValue]; rw [mul_comm x y])

theorem sample_right (j : ℕ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    OpenTest (sample j x) 3182 := by
  refine sample_test (f:=fun s y => jointValue s x y j) fun s hs => ?_
  exact ((regular_right hs hx j).scale (by norm_num : (0:ℝ) < 338)).add
    ((rescale hx (shared_test hs j)).scale (by norm_num : (0:ℝ) < 171))

theorem sample_estimate {P : Process} (hg : Good coarse)
    (hc : Reference.Accurate P.data.μ coarse (22/10^11)) (j : ℕ) :
    (∫ p, BypassNext.test j p ∂P.data.law) ≤ twice coarse (sample j)+1/10^5 := by
  have hi : Integrable (fun p : Pair => sample j p.1 p.2) P.data.law := by
    simp_rw [sample_eq]; exact (test_mean P j).integrable
  have he := Hardy.two hg hc hi (fun _ => sample_left j) (fun _ => sample_right j)
  simp_rw [sample_eq] at he
  exact (sub_le_iff_le_add'.mp ((abs_le.mp he).2.trans (by norm_num :
    (22/10^11:ℝ)*3182+22/10^11*3182 ≤ 1/10^5)))

variable {D A B : ℤ} (hd : 1 < (D:ℝ)) (ha : (A:ℝ)/D ∈ Ioc (0:ℝ) 1)
    (hb : (B:ℝ)/D ∈ Ioc (0:ℝ) 1)
include hd ha hb

theorem upper_price (j : ℕ) :
    sample j ((A:ℝ)/D) ((B:ℝ)/D) ≤ (price D A B j:ℝ)/(480*unitCost) := by
  let q := newton (A*B) 10
  unfold price; dsimp only
  split
  next h =>
    obtain ⟨hn,hl,hu⟩ := h
    have hh (s : ℤ) (hs : (s:ℝ)/20 ∈ Icc (0:ℝ) 1) :
        jointValue ((s:ℝ)/20) ((A:ℝ)/D) ((B:ℝ)/D) j * unitCost ≤ (joint D s A B q j:ℝ) := by
      have h₁ := (le_div_iff₀ positive).mp (normal_upper hd ha hb hs j)
      have h₂ := (le_div_iff₀ positive).mp (shared_upper hd ha hb hs hn hl hu j)
      unfold jointValue joint q
      push_cast
      linarith only [h₁,h₂]
    have h₁ := hh 17 (by constructor <;> norm_num)
    have h₂ := hh 10 (by constructor <;> norm_num)
    have h₃ := hh 0 (by constructor <;> norm_num)
    norm_num only [Int.cast_ofNat,Int.cast_zero,zero_div] at h₁ h₂ h₃
    rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 480) positive)]
    unfold sample
    push_cast
    unfold q at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  exact (sample_bound ha hb j).trans (by rw [precision]; norm_num)

omit hd ha hb

theorem upper_twice (hg : Good coarse) (j : ℕ) :
    twice coarse (sample j) ≤ (totalPrice den coarse j:ℝ)/(480*unitCost*(mass coarse:ℝ)^2) := by
  rw [sq,← mul_assoc]
  refine upper_rule hg (g:=fun x => FixedLog.total coarse (fun y => price den x y j))
    fun p hp => ?_
  exact upper_rule hg fun q hq => upper_price (D:=den) (by norm_num [den])
    (hg.loc hp) (hg.loc hq) j

theorem price_estimate (hg : Good coarse) (hv : verify den coarse = true) {j : ℕ} (hj : j ≤ 8) :
    twice coarse (sample j) ≤ (budget j:ℝ)/100 := by
  have hh := hv
  simp only [verify,List.all_eq_true,decide_eq_true_eq] at hh
  have hz : (0:ℝ) < mass coarse := by exact_mod_cast hg.1
  have hd : (0:ℝ) < 480 * unitCost * (mass coarse : ℝ)^2 :=
    mul_pos (mul_pos (by norm_num) positive) (pow_pos hz _)
  refine (upper_twice hg j).trans ((div_le_div_iff₀ hd (by norm_num)).mpr ?_)
  rw [mul_comm _ (100:ℝ)]
  exact_mod_cast (hh j (List.mem_range.mpr (by omega)))

def top (j : ℕ) := (budget j:ℝ)/100+1/10^5

theorem scalar (j : ℕ) (hj : j ≤ 8) :
    β*(hi (j+1):ℝ)*top j ≤ if j = 8 then 10 else hvec j := by
  interval_cases j <;> norm_num [β,hi,panel,top,budget,hvec]

variable {P : Process} (hg : Good coarse) (hv : verify den coarse = true)
    (hc : Reference.Accurate P.data.μ coarse (22/10^11))
include hg hv hc

theorem initial [P.data.Bounds] {j : ℕ} (hj : j ≤ 8) :
    β*moment P.data.ν (j+1)*(∫ p, BypassNext.test j p ∂P.data.law) ≤ if j = 8 then 10 else hvec j := by
  have he := (sample_estimate hg hc j).trans (add_le_add_right (price_estimate hg hv hj) _)
  have ht := (test_mean P j).nonneg (fun p => (test_mem j p).1)
  have hh := (P.data.caps (j+1) (by omega) (by omega)).2
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hh β_pos.le) he ht
    (mul_nonneg β_pos.le ((moment_nonneg _ _).trans hh))) (scalar j hj)

theorem check [P.data.Bounds] : SchurCheck P := by
  intro j
  rcases lt_or_ge j 8 with h|h
  · simpa only [if_neg h.ne] using initial hg hv hc h.le
  have hh := (initial hg hv hc (le_refl 8))
  rw [if_pos rfl] at hh
  refine le_trans ?_ (hh.trans (hmin _))
  have he := (test_mean P j).mono (test_mean P 8) (fun p => test_anti p h)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (moment_anti P.data.ν (Nat.succ_le_succ h)) β_pos.le)
    he ((test_mean P j).nonneg (fun p => (test_mem j p).1))
    (mul_nonneg β_pos.le (moment_nonneg _ _))

#print axioms scalar
#print axioms check

end BypassNext.Profile
