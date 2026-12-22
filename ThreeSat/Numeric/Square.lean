module
public import ThreeSat.Numeric.Algebra
import all ThreeSat.Numeric.Algebra
@[expose] public section


/-! A finite square cover refined adaptively. A failed check is inconclusive. -/

namespace ThreeSat.Numeric

open Plane Set

def atCell (test : Plane → Plane → Bool) (i j w : ℤ) :=
  test ⟨i,w,0,0⟩ ⟨j,0,w,0⟩

/-- The last level has half-width b in units of 1/scale. -/
def cells (test : Plane → Plane → Bool) (b : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0,i,j => atCell test i j b
  | n+1,i,j =>
    let w := 2^n*b
    atCell test i j (2*w) ||
      (cells test b n (i-w) (j-w) && cells test b n (i-w) (j+w) &&
       cells test b n (i+w) (j-w) && cells test b n (i+w) (j+w))

def square (test : Plane → Plane → Bool) (depth : ℕ) : Bool :=
  let b := (2:ℤ)^(35-depth)
  decide (2^depth*b = scale/2) && cells test b depth (scale/2) (scale/2)

/-- A test can prove any statement about the inputs it encloses. -/
def Sound (test : Plane → Plane → Bool) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ {s t X Y : ℝ} {x y : Plane}, |s| ≤ 1 → |t| ≤ 1 → Tracks s t x X → Tracks s t y Y →
    X ∈ Icc (0:ℝ) 1 → Y ∈ Icc (0:ℝ) 1 → test x y = true → P X Y

private theorem next_axis {s X : ℝ} {i w : ℤ} (hs : |s| ≤ 1)
    (hx : X * (scale:ℝ) = i + s*(2*w)) :
    ∃ k : ℤ, (k = i-w ∨ k = i+w) ∧ ∃ t : ℝ, |t| ≤ 1 ∧ X * (scale:ℝ) = k + t*w := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  rcases le_total s 0 with h|h
  · exact ⟨i-w,.inl rfl,2*s+1,abs_le.mpr ⟨by linarith, by linarith⟩,by
      push_cast; rw [hx]; ring⟩
  · exact ⟨i+w,.inr rfl,2*s-1,abs_le.mpr ⟨by linarith, by linarith⟩,by
      push_cast; rw [hx]; ring⟩

variable {test : Plane → Plane → Bool} {P : ℝ → ℝ → Prop} {X Y : ℝ}

theorem cells_sound (h : Sound test P) {b : ℤ} (hX : X ∈ Icc (0:ℝ) 1)
    (hY : Y ∈ Icc (0:ℝ) 1) (n : ℕ) {i j : ℤ} {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hx : X * (scale:ℝ) = i + s*↑((2:ℤ)^n*b))
    (hy : Y * (scale:ℝ) = j + t*↑((2:ℤ)^n*b)) (ok : cells test b n i j = true) : P X Y := by
  have step {u v w : ℤ} {a c : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1)
      (ex : X * (scale:ℝ) = u + a*w) (ey : Y * (scale:ℝ) = v + c*w)
      (check : atCell test u v w = true) : P X Y :=
    h ha hc (by simp [Tracks, val, ex]) (by simp [Tracks, val, ey]) hX hY check
  induction n generalizing i j s t with
  | zero =>
    simp only [pow_zero, one_mul] at hx hy
    exact step hs ht hx hy ok
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hx hy
    rw [cells, Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · exact step hs ht hx hy ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨ll,lr⟩,rl⟩,rr⟩ := ok
    simp only [Int.cast_mul, Int.cast_ofNat] at hx hy
    let w := (2:ℤ)^n * b
    have e : (w:ℝ) = (2:ℝ)^n*b := by simp [w]
    have hx' : X * (scale:ℝ) = i + s*(2*w) := by simpa [e] using hx
    have hy' : Y * (scale:ℝ) = j + t*(2*w) := by simpa [e] using hy
    obtain ⟨k,hk,a,ha,ex⟩ := next_axis hs hx'
    obtain ⟨l,hl,c,hc,ey⟩ := next_axis ht hy'
    apply ih ha hc ex ey
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> assumption

theorem square_sound (h : Sound test P) {depth : ℕ} (ok : square test depth = true)
    (hX : X ∈ Icc (0:ℝ) 1) (hY : Y ∈ Icc (0:ℝ) 1) : P X Y := by
  simp only [square, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine cells_sound h hX hY _ (s := 2*X-1) (t := 2*Y-1) ?_ ?_ ?_ ?_ ok.2
  · rw [abs_le]
    constructor <;> linarith [hX.1,hX.2]
  · rw [abs_le]
    constructor <;> linarith [hY.1,hY.2]
  · rw [ok.1]
    norm_num [scale]
    ring
  · rw [ok.1]
    norm_num [scale]
    ring

end ThreeSat.Numeric
