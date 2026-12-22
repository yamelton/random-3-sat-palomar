module
public import ThreeSat.MeanSeries
import all ThreeSat.MeanSeries
public import ThreeSat.Linear.Gram
import all ThreeSat.Linear.Gram
@[expose] public section


/-! Euclidean estimates on real rectangular arrays. -/
open Set Filter Finset Real MeasureTheory
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Euclid

open ThreeSat.Linear

def total (n m : ℕ) (f : Mat) := ∑ i ∈ range n, ∑ j ∈ range m, f i j
def dot (n m : ℕ) (x y : Mat) := total n m fun i j => x i j*y i j
def energy (n m : ℕ) (x : Mat) := total n m fun i j => x i j^2
def radius (n m : ℕ) (x : Mat) := √(energy n m x)

structure Cap (n m : ℕ) (x : Mat) (v : ℝ) : Prop where
  pos : 0 ≤ v
  bound : energy n m x ≤ v^2

variable {n m : ℕ} {x y : Mat} {a b : ℝ}

theorem mono (h : ∀ i < n, ∀ j < m, x i j ≤ y i j) :
    total n m x ≤ total n m y :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)

theorem congr (h : ∀ i < n, ∀ j < m, x i j = y i j) :
    total n m x = total n m y :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)

theorem add (n m : ℕ) (x y : Mat) :
    total n m (fun i j => x i j+y i j) = total n m x + total n m y := by
  simp only [total,sum_add_distrib]

theorem sub (n m : ℕ) (x y : Mat) :
    total n m (fun i j => x i j-y i j) = total n m x - total n m y := by
  simp only [total,sum_sub_distrib]

theorem mul (n m : ℕ) (a : ℝ) (x : Mat) :
    total n m (fun i j => a*x i j) = a*total n m x := by simp only [total,mul_sum]

theorem sep (n m : ℕ) (x y : ℕ → ℝ) :
    total n m (fun i j => x i*y j) = (∑ i ∈ range n, x i)*(∑ j ∈ range m, y j) :=
  (sum_mul_sum ..).symm

theorem nn (n m : ℕ) (x : Mat) : 0 ≤ energy n m x :=
  by unfold energy total; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem rsq (n m : ℕ) (x : Mat) : radius n m x ^ 2 = energy n m x :=
  Real.sq_sqrt (nn ..)

theorem rad (n m : ℕ) (x : Mat) : Cap n m x (radius n m x) :=
  ⟨Real.sqrt_nonneg _, (rsq n m x).ge⟩

theorem Cauchy (n m : ℕ) (x y : Mat) :
    dot n m x y ^ 2 ≤ energy n m x * energy n m y := by
  simpa only [dot,energy,total,Finset.sum_product] using sum_mul_sq_le_sq_mul_sq
    ((range n) ×ˢ (range m)) (fun p => x p.1 p.2) (fun p => y p.1 p.2)

namespace Cap

theorem le (h : Cap n m x a) : radius n m x ≤ a :=
  Real.sqrt_le_iff.mpr ⟨h.pos,h.bound⟩

theorem mono (h : Cap n m x a) (hu : a ≤ b) : Cap n m x b :=
  ⟨h.pos.trans hu,h.bound.trans (pow_le_pow_left₀ h.pos hu _)⟩

theorem dominate (h : Cap n m x a) (hu : ∀ i < n, ∀ j < m, |y i j| ≤ |x i j|) :
    Cap n m y a := by
  refine ⟨h.pos,le_trans (Euclid.mono ?_) h.bound⟩
  intro i hi j hj
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu i hi j hj) 2

theorem pair (h : Cap n m x a) (k : Cap n m y b) :
    |dot n m x y| ≤ a*b := by
  have hh := (Cauchy n m x y).trans (mul_le_mul h.bound k.bound (nn ..) (sq_nonneg _))
  rw [← mul_pow] at hh
  exact le_of_sq_le_sq (by rwa [sq_abs]) (mul_nonneg h.pos k.pos)

theorem add (h : Cap n m x a) (k : Cap n m y b) : Cap n m (fun i j => x i j+y i j) (a+b) := by
  refine ⟨add_nonneg h.pos k.pos,?_⟩
  have he : energy n m (fun i j => x i j+y i j) =
      energy n m x + 2*dot n m x y + energy n m y := by
    simp only [energy,dot,total,add_sq,mul_assoc,sum_add_distrib,← mul_sum]
  rw [he]
  linarith only [h.bound,k.bound,(abs_le.mp (h.pair k)).2]

theorem neg (h : Cap n m x a) : Cap n m (fun i j => - x i j) a :=
  h.dominate (fun _ _ _ _ => by rw [abs_neg])

theorem sub (h : Cap n m x a) (k : Cap n m y b) : Cap n m (fun i j => x i j-y i j) (a+b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem scale (h : Cap n m x a) {c : ℝ} (hc : 0 ≤ c) :
    Cap n m (fun i j => c*x i j) (c*a) := by
  refine ⟨mul_nonneg hc h.pos,?_⟩
  simp only [energy,mul_pow,Euclid.mul]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

theorem limit (h : Cap n m x a) {r s : ℕ} (hr : r ≤ n) (hs : s ≤ m) : Cap r s x a :=
  ⟨h.pos,le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hr)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)) <|
      le_trans (sum_le_sum (fun _ _ =>
        sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun _ _ _ => sq_nonneg _))) h.bound⟩

end Cap
end ThreeSat.Euclid
