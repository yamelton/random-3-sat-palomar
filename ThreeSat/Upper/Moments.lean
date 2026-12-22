module
public import ThreeSat.Upper.Insertion
import all ThreeSat.Upper.Insertion
@[expose] public section


/-!
The one-step inequality. For h independent replicas the probability that a
new clause is forced in all replicas is the third moment of a fraction of
signed literals. This is a finite identity with no independence assumption on
which variables are forced within a replica.
-/

open OAI.DilutedSpinGlass Finset Real
noncomputable section

namespace ThreeSat.Upper

variable {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω]

theorem expect_product (P : FiniteLaw A) (f : A → ℝ) (k : ℕ) :
    (iid P k).expect (fun x => ∏ i, f (x i)) = P.expect f ^ k := by
  unfold iid
  rw [FiniteLaw.expect_pi_product (fun _ : Fin k => P) (fun _ => f)]
  simp

/-- Finite approximations may have atoms at either endpoint. -/
structure Trial (A : Type*) [Fintype A] where
  law : FiniteLaw A
  x : A → ℝ
  unit : ∀ a, x a ∈ Set.Icc (0 : ℝ) 1

namespace Trial
variable (T : Trial A)

def product {k : ℕ} (a : Fin k → A) := ∏ i, T.x (a i)
def moment (h : ℕ) := T.law.expect (fun a => (T.x a)^h)
def clauseTerm (a : ℝ) := (iid T.law 3).expect (fun y => loss a (T.product y))

theorem product_unit {k : ℕ} (y : Fin k → A) : T.product y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg (fun _ _ => (T.unit _).1),
    prod_le_one₀ (fun _ _ => (T.unit _).1) (fun _ _ => (T.unit _).2)⟩

theorem moment_nonneg (h : ℕ) : 0 ≤ T.moment h :=
  T.law.expect_nonneg (fun _ => pow_nonneg (T.unit _).1 _)

theorem product_moment (k h : ℕ) :
    (iid T.law k).expect (fun y => (T.product y)^h) = T.moment h ^ k := by
  unfold moment product
  simp_rw [← Finset.prod_pow]
  exact expect_product T.law (fun a => (T.x a)^h) k

end Trial

/-- A positive-coefficient series with the moment index starting at 1. -/
def coeff (a : ℝ) (j : ℕ) := attenuation a ^ (j+1) / (j+1)

theorem coeff_nonneg {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : 0 ≤ coeff a j :=
  div_nonneg (pow_nonneg (att_nonneg ha) _) (by positivity)

theorem loss_series {a u : ℝ} (ha : 0 ≤ a) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => coeff a j * u^(j+1)) (loss a u) := by
  have ht : |attenuation a * u| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (att_nonneg ha) hu.1)]
    linarith [attenuated_pos ha hu.2]
  convert! Real.hasSum_pow_div_log_of_abs_lt_one ht using 1
  funext j
  rw [coeff, mul_pow, div_mul_eq_mul_div]

theorem law_series {a : ℝ} (ha : 0 ≤ a) (P : FiniteLaw A) (g : A → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => coeff a j * P.expect (fun x => (g x)^(j+1)))
      (P.expect (fun x => loss a (g x))) := by
  simp_rw [← FiniteLaw.expect_mul_left]
  exact hasSum_sum (fun x _ => (loss_series ha (hg x)).mul_left (P.weight x))

/-- If the moment comparison holds for every positive integer, it holds for
the logarithmic costs as well. -/
theorem law_comparison {a : ℝ} (ha : 0 ≤ a)
    (P : FiniteLaw A) (g : A → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (Q : FiniteLaw B) (k : B → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1)
    (R : FiniteLaw Ω) (u : Ω → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i : ℕ, 3 * P.expect (fun x => (g x)^i) ≤
      Q.expect (fun x => (k x)^i) + 2 * R.expect (fun x => (u x)^i)) :
    3 * P.expect (fun x => loss a (g x)) ≤ Q.expect (fun x => loss a (k x)) +
      2 * R.expect (fun x => loss a (u x)) := by
  refine hasSum_le ?_ ((law_series ha P g hg).mul_left 3)
    ((law_series ha Q k hk).add ((law_series ha R u hu).mul_left 2))
  intro j
  linarith only [mul_le_mul_of_nonneg_left (h (j+1)) (coeff_nonneg ha j)]

/-- Replication exchanges the observable and the state being averaged. -/
theorem swap_moment (P : FiniteLaw A) (Q : FiniteLaw Ω) (f : Ω → A → ℝ) (h : ℕ) :
    P.expect (fun a => (Q.expect (fun x => f x a))^h) =
    (iid Q h).expect (fun ys => P.expect (fun a => ∏ j, f (ys j) a)) := by
  rw [← FiniteLaw.expect_comm P (iid Q h) (fun a ys => ∏ j, f (ys j) a)]
  exact P.expect_congr fun a => (expect_product Q (fun x => f x a) h).symm

theorem cube_tangent {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    3 * b^2 * x ≤ x^3 + 2 * b^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-b)) (add_nonneg hx (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb))]

variable {n : ℕ}

/-- The atomic event that the entire clause is forced false is a product.
The three slots need not use distinct variables. -/
theorem forced_product (C : Cost n) (l : Fin 3 → Lit n) :
    flag (forced C (clauseBad l)) = ∏ i, flag (forced C (litBad (l i))) := by
  rw [forced_clause]
  simp only [flag, Fintype.prod_ite_zero, prod_const_one]
  split_ifs <;> rfl

def overlap (R : FiniteLaw (Lit n)) (C : Ω → Cost n) {h : ℕ} (ys : Fin h → Ω) :=
  R.expect (fun l => ∏ j, flag (forced (C (ys j)) (litBad l)))

omit [Fintype Ω] in
theorem overlap_nonneg (R : FiniteLaw (Lit n)) (C : Ω → Cost n) {h : ℕ} (ys : Fin h → Ω) :
    0 ≤ overlap R C ys :=
  R.expect_nonneg (fun _ => prod_nonneg (fun _ _ => (flag_unit _).1))

theorem risk_moment (R : FiniteLaw (Lit n)) (Q : FiniteLaw Ω)
    (C : Ω → Cost n) (h : ℕ) :
    R.expect (fun l => (risk Q C (litBad l))^h) = (iid Q h).expect (overlap R C) :=
  swap_moment R Q (fun x l => flag (forced (C x) (litBad l))) h

theorem clause_moment (R : FiniteLaw (Lit n)) (Q : FiniteLaw Ω)
    (C : Ω → Cost n) (h : ℕ) :
    (iid R 3).expect (fun l => (risk Q C (clauseBad l))^h) =
      (iid Q h).expect (fun ys => overlap R C ys ^ 3) := by
  unfold risk
  rw [swap_moment (iid R 3) Q (fun x l => flag (forced (C x) (clauseBad l)))]
  apply FiniteLaw.expect_congr
  intro ys
  unfold overlap
  rw [← expect_product R (fun l => ∏ j, flag (forced (C (ys j)) (litBad l))) 3]
  apply FiniteLaw.expect_congr
  intro l
  simp_rw [forced_product]
  rw [Finset.prod_comm]

abbrev Offer (A : Type*) (n : ℕ) := (Fin 2 → A) × Lit n

def offers (T : Trial A) (R : FiniteLaw (Lit n)) : FiniteLaw (Offer A n) :=
  (iid T.law 2).bind (fun _ => R)

def offerRisk (T : Trial A) (Q : FiniteLaw Ω) (C : Ω → Cost n) (e : Offer A n) :=
  T.product e.1 * risk Q C (litBad e.2)

theorem offerRisk_unit (T : Trial A) (Q : FiniteLaw Ω) (C : Ω → Cost n) (e : Offer A n) :
    offerRisk T Q C e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (T.product_unit _).1 (risk_unit C Q _).1,
    (mul_le_of_le_one_right (T.product_unit _).1 (risk_unit C Q _).2).trans (T.product_unit _).2⟩

theorem offer_moment (T : Trial A) (R : FiniteLaw (Lit n)) (Q : FiniteLaw Ω)
    (C : Ω → Cost n) (h : ℕ) :
    (offers T R).expect (fun e => (offerRisk T Q C e)^h) =
      T.moment h ^ 2 * (iid Q h).expect (overlap R C) := by
  unfold offers
  rw [FiniteLaw.expect_bind]
  simp only [offerRisk, mul_pow, FiniteLaw.expect_mul_left, FiniteLaw.expect_mul_right,
    Trial.product_moment, risk_moment]

theorem insertion_comparison {a : ℝ} (ha : 0 ≤ a)
    (T : Trial A) (R : FiniteLaw (Lit n)) (Q : FiniteLaw Ω) (C : Ω → Cost n) :
    3 * (offers T R).expect (fun e => loss a (offerRisk T Q C e)) ≤
      (iid R 3).expect (fun l => loss a (risk Q C (clauseBad l))) + 2 * T.clauseTerm a := by
  apply law_comparison ha (offers T R) _ (offerRisk_unit T Q C) (iid R 3) _
    (fun _ => risk_unit C Q _) (iid T.law 3) T.product T.product_unit
  intro h
  rw [offer_moment, clause_moment, Trial.product_moment, ← mul_assoc,
    ← FiniteLaw.expect_mul_left, ← FiniteLaw.expect_const (iid Q h) (2 * T.moment h ^ 3),
    ← FiniteLaw.expect_add]
  exact FiniteLaw.expect_mono _ fun _ =>
    cube_tangent (overlap_nonneg R C _) (T.moment_nonneg h)

end ThreeSat.Upper
