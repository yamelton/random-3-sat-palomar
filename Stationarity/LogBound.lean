module
public import Stationarity.Silent
import all Stationarity.Silent
public import Stationarity.Laws
import all Stationarity.Laws
@[expose] public section


/-!
Symbolic log-moment bootstrap of Proposition B.4.
All inputs specific to numerical comparisons are parameters. The row
majorants, posterior entropy identity and H series are kept separate.
First index m represents n = m + 2. H denotes the deficit H_a - H.
-/
open Set
noncomputable section
namespace Stationarity
namespace LogBound

def Jrow (a c : Index → ℝ) (m : ℕ) : ℝ :=
  (c (m,0) - a (m,0)) / (m+2:ℝ)

def changes (a c : Index → ℝ) (i : Index) := c i ^ 2 - a i ^ 2

def drift (b : ℕ → ℝ) (i : Index) :=
  ((i.1:ℝ)+1)*b i.2 - ((i.1:ℝ)+2)*b (i.2+1)

/-- The signed coefficient from the logarithm of the opposite row. -/
def correction (r : ℝ) (a c : Index → ℝ) (b : ℕ → ℝ) (i : Index) :=
  (3*r/2)*momentWeight i*drift b i*changes a c i

def price (r T : ℝ) (b : ℕ → ℝ) (f : Index → ℝ) (i : Index) (z : ℝ) : ℝ :=
  (3*r/2)*(2*z+drift b i)-T*f i

def upperRow (r T : ℝ) (b : ℕ → ℝ) (f a U : Index → ℝ) (i : Index) :=
  (U i+a i)/((i.1:ℝ)+1) * max (price r T b f i (U i)) 0

def paid (r T : ℝ) (b : ℕ → ℝ) (f a c : Index → ℝ) (i : Index) :=
  momentWeight i * price r T b f i (c i) * changes a c i

variable {a c U f : Index → ℝ} {r T J H R Δ : ℝ} {b : ℕ → ℝ}

theorem paid_le (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) (hac : ∀ i, a i ≤ c i)
    (hu : ∀ i, c i ≤ U i) (he : ∀ i : Index, c i - a i ≤ c (i.1,0) - a (i.1,0))
    (i : Index) :
    paid r T b f a c i ≤ Jrow a c i.1 * upperRow r T b f a U i := by
  have hp : price r T b f i (c i) ≤ max (price r T b f i (U i)) 0 := by
    refine le_trans ?_ (le_max_left _ _)
    unfold price
    have hh := hu i
    nlinarith
  have hw := (momentWeight_pos i).le
  have hc := (ha i).trans (hac i)
  have he0 := sub_nonneg.mpr (hac i)
  have h1 := mul_nonneg he0 (add_nonneg hc (ha i))
  have h2 := mul_le_mul (he i) (add_le_add (hu i) (le_refl (a i)))
    (add_nonneg hc (ha i)) (he0.trans (he i))
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul hp h2 h1 (le_max_right _ _)) hw
  unfold paid changes Jrow upperRow
  rw [show c i ^ 2 - a i ^ 2 = (c i-a i)*(c i+a i) by ring, mul_assoc]
  refine h3.trans_eq ?_
  unfold momentWeight
  field_simp

/-- Subtract T times the information deficit, sum in the prior exponent
first, and use the exact n-th contribution to J as the row weight. -/
theorem sum_paid_le (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) (hac : ∀ i, a i ≤ c i)
    (hu : ∀ i, c i ≤ U i) (he : ∀ i : Index, c i - a i ≤ c (i.1,0) - a (i.1,0))
    (hJ : HasSum (Jrow a c) J)
    (hrows : ∀ m : ℕ, ∃ B ≤ R, HasSum (fun l => upperRow r T b f a U (m,l)) B)
    {A : ℝ} (hA : HasSum (paid r T b f a c) A) :
    A ≤ R * J := by
  have hsum : HasSum (fun m => ∑' l, paid r T b f a c (m,l)) A :=
    hA.prod_fiberwise (fun m => (hA.summable.prod_factor m).hasSum)
  refine hasSum_le ?_ hsum (hJ.mul_left R)
  intro m
  obtain ⟨B,hB,hrw⟩ := hrows m
  have hn : 0 ≤ Jrow a c m := div_nonneg (sub_nonneg.mpr (hac _)) (by positivity)
  have h := hasSum_le (fun l => paid_le (T := T) (b := b) (f := f) hr ha hac hu he (m,l))
    (hA.summable.prod_factor m).hasSum (hrw.mul_left (Jrow a c m))
  exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hB hn)

/-- The first insertion at the final stationary law pays for the nonlinear
variable term via the right tangent. The opposite row appears explicitly. -/
theorem bootstrap (P : Comparison 2 r momentWeight a c a Δ) (hf : FinalSlope P)
    (D : SpectralData P.site)
    (hlog : HasSum (correction r a c b) (J - (P.site.value 1 - P.site.value 0)))
    (hH : HasSum (fun i => momentWeight i * f i * changes a c i) H)
    (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) (hac : ∀ i, a i ≤ c i)
    (hu : ∀ i, c i ≤ U i) (he : ∀ i : Index, c i - a i ≤ c (i.1,0) - a (i.1,0))
    (hJ : HasSum (Jrow a c) J)
    (hrows : ∀ m : ℕ, ∃ B ≤ R, HasSum (fun l => upperRow r T b f a U (m,l)) B)
    (hR : R < 1) :
    J ≤ T*H / (1-R) := by
  unfold FinalSlope at hf
  have hs : HasSum (paid r T b f a c)
      (P.site.slope 1 + (J - (P.site.value 1 - P.site.value 0)) - T*H) := by
    apply ((hf.add hlog).sub (hH.mul_left T)).congr_fun
    intro i
    unfold paid correction changes price
    ring
  have h := sum_paid_le hr ha hac hu he hJ hrows hs
  rw [le_div_iff₀ (sub_pos.mpr hR)]
  linarith only [h, P.site.right_tangent D.nonneg]

theorem cap_from_ratio {x y γ J β δ : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (he : y-x ≤ γ*J) (hb : β*y ≤ x) (hc : γ*J*(1-β) < 4*δ) :
    (y-x)^2 < 4*δ*y := by
  have hy := hx.trans_le hxy
  have hp := sub_nonneg.mpr hxy
  have h := mul_le_mul he (show y-x ≤ (1-β)*y by linarith) hp (hp.trans he)
  rw [sq]
  exact h.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hc hy)

theorem cap_from_first {x y δ : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hc : y-x < 4*δ) : (y-x)^2 < 4*δ*y := by
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (sub_le_self y hx.le) (sub_nonneg.mpr hxy)).trans_lt
    (by rw [mul_comm]; exact mul_lt_mul_of_pos_right hc (hx.trans_le hxy))

end LogBound
end Stationarity

