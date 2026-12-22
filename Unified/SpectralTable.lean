module
public import Unified.SpectralSign
import all Unified.SpectralSign
@[expose] public section


/-!
The concrete mixed table. The smaller of the two counts can be put on
the inside. Only the cases with an inner count 0 or 1 need to be
evaluated for the boundary data.
-/
open Set MeasureTheory Filter
noncomputable section
namespace Stationarity.PoissonMix
open Signs AddClause

def merge (z y : Pair) : Pair := (glue (z.1,y.1),glue (z.2,y.2))
def combine (d : ℕ) (Q R : Law) (i j : ℕ) :=
  conditioned d Q (fun z => conditioned d R (fun y => site (merge z y)) j) i
def actual (d : ℕ) (Q R : Law) : Table := fun i j =>
  if j ≤ i then combine d Q R i j else combine d R Q j i

theorem glue_zero (z : Square) : glue (z,0) = z := by
  ext <;> simp [glue,flipPair,flipUnit,pairProduct]

theorem combine_zero (d : ℕ) (Q R : Law) (i : ℕ) :
    combine d Q R i 0 = conditioned d Q site i := by
  have E (z : Pair) : conditioned d R (fun y => site (merge z y)) 0 = site z := by
    simp [conditioned,pairLaw,fixedRow,Measure.dirac_prod]
    rw [Measure.map_dirac (show Measurable (Prod.mk ((0,0):Square) : Square → Pair) by fun_prop),
      integral_dirac]
    change site (glue (z.1,0),glue (z.2,0)) = site z
    rw [glue_zero,glue_zero]
  unfold combine
  simp_rw [E]

theorem site_comm (z : Pair) : site z.swap = site z := by
  unfold site Z pri post
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm (z.2.1:ℝ), mul_comm (z.2.2:ℝ)]

theorem inner_one (d : ℕ) (R : Law) (z : Pair) :
    conditioned d R (fun y => site (merge z y)) 1 =
      (1/2:ℝ) * raw d R z.swap + (1/2:ℝ) * raw d R z := by
  have hm : Measurable (fun y => site (merge z y)) := by
    have hg : Measurable site := by unfold site bracket; fun_prop
    exact hg.comp ((glue_m.comp (measurable_const.prodMk measurable_fst)).prodMk
      (glue_m.comp (measurable_const.prodMk measurable_snd)))
  have e₀ : (∫ y, site (merge z y) ∂pairLaw d R 0 1) = raw d R z.swap := by
    rw [pairLaw,show fixedRow d R 1 = warning d R by exact flip_invol (warning d R)]
    change (∫ y, site (merge z y) ∂(Measure.dirac (0:Square)).prod (warning d R : Measure Square)) = _
    rw [Measure.dirac_prod,integral_map
      (show Measurable (Prod.mk (0:Square) : Square → Pair) by fun_prop).aemeasurable
      hm.aestronglyMeasurable]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [← insert_site, ← site_comm (merge z (0,x))]
    simp [merge,insert,glue_zero]
  have e₁ : (∫ y, site (merge z y) ∂pairLaw d R 1 0) = raw d R z := by
    rw [pairLaw,show fixedRow d R 1 = warning d R by exact flip_invol (warning d R)]
    change (∫ y, site (merge z y) ∂(warning d R : Measure Square).prod (Measure.dirac (0:Square))) = _
    rw [Measure.prod_dirac,integral_map
      (show Measurable (fun x : Square => (x, (0 : Square))) by fun_prop).aemeasurable
      hm.aestronglyMeasurable]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    rw [← insert_site]
    simp [merge,insert,glue_zero]
  rw [conditioned,Finset.Nat.sum_antidiagonal_succ]
  simp [e₀,e₁]

variable {Q R : Law} {d : ℕ}

theorem cond_swap (Q : Law) (d n : ℕ) (g : Pair → ℝ) :
    conditioned d Q (fun z => g z.swap) n = conditioned d Q g n := by
  unfold conditioned
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e := Finset.mem_antidiagonal.mp hp
  have k : Nat.choose n p.1 = Nat.choose n p.2 := by rw [← e]; exact Nat.choose_symm_add
  simp only [pairLaw,Prod.fst_swap,Prod.snd_swap,k,integral_prod_swap]

theorem combine_one (hq : PriorSurvival Q) (cq : Calibrated (Q : Measure Square))
    (cr : Calibrated (R : Measure Square)) (d n : ℕ) :
    combine d Q R n 1 = conditioned d Q (raw d R) n := by
  unfold combine
  simp_rw [inner_one]
  conv_rhs =>
    rw [show conditioned d Q (raw d R) n =
      1/2 * conditioned d Q (fun z => raw d R z.swap) n +
      1/2 * conditioned d Q (raw d R) n by rw [cond_swap]; ring]
  unfold conditioned
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hi (i j : ℕ) : Integrable (raw d R) (pairLaw d Q i j) :=
    (raw_integral (fixedRow_calibrated cq d i) (fixedRow_calibrated cq d j) cr
      ⟨fixed_safe hq d _, (inverse_row hq d _).1⟩).1
  have hs : Integrable (fun z : Pair => raw d R z.swap) (pairLaw d Q p.1 p.2) := by
    have hh := hi p.2 p.1
    unfold pairLaw at hh
    rw [← Measure.prod_swap] at hh
    exact hh.comp_measurable measurable_swap
  rw [integral_add (hs.const_mul (1/2:ℝ)) ((hi p.1 p.2).const_mul (1/2:ℝ)),
      integral_const_mul,integral_const_mul]
  ring

theorem actual_old (d : ℕ) (Q R : Law) (i : ℕ) :
    actual d Q R i 0 = conditioned d Q site i := by simp [actual, combine_zero]

theorem actual_fresh (d : ℕ) (Q R : Law) (j : ℕ) :
    actual d Q R 0 j = conditioned d R site j := by
  cases j with
  | zero =>
    rw [actual_old]
    simp [conditioned,pairLaw,fixedRow]
  | succ j => simp [actual,combine_zero]

theorem actual_left (hq : PriorSurvival Q) (cq : Calibrated (Q : Measure Square))
    (hr : PriorSurvival R) (cr : Calibrated (R : Measure Square)) (d n : ℕ) :
    delta (actual d Q R) n 0 = conditioned d Q (added d Q R) n := by
  rw [delta,actual_old,cond_succ hq cq,cond_added hq cq cq cr]
  congr 1
  cases n with
  | zero => rw [actual_fresh,cond_succ hr cr,cond_zero,cond_zero]
  | succ n => simp [actual,combine_one hq cq cr]

theorem actual_right (hq : PriorSurvival Q) (cq : Calibrated (Q : Measure Square))
    (hr : PriorSurvival R) (cr : Calibrated (R : Measure Square)) (d n : ℕ) :
    delta (actual d Q R) 0 n = conditioned d R (added d Q R) n := by
  rw [delta,actual_fresh,cond_succ hr cr,cond_added hr cr cq cr]
  congr 1
  match n with
  | 0 => rw [actual_old,cond_succ hq cq,cond_zero,cond_zero]
  | 1 =>
    rw [actual,if_pos (le_refl _),combine_one hq cq cr,cond_one hq cq cr,cond_one hr cr cq,
      site_swap]
  | n+2 =>
    rw [actual,if_neg (by omega),combine_one hr cr cq]

variable {ρ : ProbabilityMeasure UnitI} {r : ℝ}

def actualCounts (hQ : PriorSurvival Q) (cQ : Calibrated (Q : Measure Square))
    (hR : PriorSurvival R) (cR : Calibrated (R : Measure Square)) (d : ℕ)
    (K : Kernel (actual d Q R)) : Counts d Q R where
  H := actual d Q R
  old := actual_old d Q R
  fresh := actual_fresh d Q R
  left := actual_left hQ cQ hR cR d
  right := actual_right hQ cQ hR cR d
  transform := K

def actualTree (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (K : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, Kernel (actual d Q R)) :
    TreeData ρ d r :=
  treeData hd hr F fun Q hQ R hR => actualCounts
    (priorSurvival_of_admissible hQ F.below F.integrable) hQ.2
    (priorSurvival_of_admissible hR F.below F.integrable) hR.2 d (K Q hQ R hR)

theorem actual_improvement (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (K : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, Kernel (actual d Q R))
    (hQ : Q ∈ admissible ρ) (hne : treeUpdate d r Q ≠ Q) :
    poissonScore d r Q < poissonScore d r (treeUpdate d r Q) :=
  (actualTree hd hr F K).improvement hQ hne

theorem actual_maximum (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (K : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, Kernel (actual d Q R)) :
    ∃ Q ∈ admissible ρ, treeUpdate d r Q = Q ∧
      ∀ R ∈ admissible ρ, poissonScore d r R ≤ poissonScore d r Q :=
  (actualTree hd hr F K).maximum

end Stationarity.PoissonMix
