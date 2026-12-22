module
public import ThreeSat.Formula
import all ThreeSat.Formula
@[expose] public section


/-!
A zero-temperature interpolation for 3-SAT. Each background is a finite
mixture of integer costs on assignments. The soft parameter a tilts the
minimum itself. No limit in an inverse temperature is used.
-/

open OAI.DilutedSpinGlass OAI.FixedClauseThreshold
open Real Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Upper

variable {n : ℕ}

abbrev Cost (n : ℕ) := Assignment n → ℕ
abbrev Constraint (n : ℕ) := Assignment n → Prop
abbrev Lit (n : ℕ) := Fin n × Bool

def optimum (C : Cost n) : ℕ :=
  univ.inf' univ_nonempty C

theorem optimum_le (C : Cost n) (s : Assignment n) : optimum C ≤ C s :=
  inf'_le _ (mem_univ s)

theorem attained (C : Cost n) : ∃ s, C s = optimum C := by
  obtain ⟨s, _, h⟩ := Finset.exists_mem_eq_inf' univ_nonempty C
  exact ⟨s, h.symm⟩

def charge (D : Constraint n) (s : Assignment n) : ℕ := if D s then 1 else 0
def forced (C : Cost n) (D : Constraint n) : Prop :=
  ∀ s, C s = optimum C → D s

/-- An integral objective can only jump by 0 or 1. The jump is 1 iff every
optimizer violates the new constraint. -/
theorem optimum_charge (C : Cost n) (D : Constraint n) :
    optimum (C + charge D) = optimum C + if forced C D then 1 else 0 := by
  obtain ⟨s, hs⟩ := attained C
  obtain ⟨u, hu⟩ := attained (C + charge D)
  have hlo := optimum_le C u
  have hhi := optimum_le (C + charge D) s
  rw [Pi.add_apply, hs] at hhi
  rw [Pi.add_apply] at hu
  by_cases h : forced C D
  · rw [if_pos h]
    have hcharge : charge D s = 1 := if_pos (h s hs)
    have hstrict : optimum C < C u + charge D u := by
      by_cases he : C u = optimum C
      · rw [show charge D u = 1 from if_pos (h u he)]
        omega
      · omega
    omega
  · rw [if_neg h]
    unfold forced at h
    push Not at h
    obtain ⟨v, hv, hfree⟩ := h
    have hh := optimum_le (C + charge D) v
    rw [Pi.add_apply, hv, show charge D v = 0 from if_neg hfree] at hh
    omega

def litBad (l : Lit n) (s : Assignment n) : Prop := s l.1 ≠ l.2

def clauseBad (l : Fin 3 → Lit n) (s : Assignment n) : Prop := ∀ i, litBad (l i) s

theorem forced_clause (C : Cost n) (l : Fin 3 → Lit n) :
    forced C (clauseBad l) ↔ ∀ i, forced C (litBad (l i)) :=
  ⟨fun h i s hs => h s hs i, fun h s hs i => h i s hs⟩

/-- Expectation with respect to the unrevealed independent activations.
Validity records an actual finite representation of the functional. -/
abbrev Background (n : ℕ) := (Cost n → ℝ) → ℝ

def Valid (S : Background n) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : FiniteLaw Ω) (C : Ω → Cost n),
    S = fun f => P.expect (fun x => f (C x))

def pureCost (c : Cost n) : Background n := fun f => f c

def insertCost (p : ℝ) (D : Constraint n) (S : Background n) : Background n :=
  fun f => (1-p)*S f + p*S (fun C => f (C + charge D))

theorem pure_valid (c : Cost n) : Valid (pureCost c) := by
  refine ⟨Unit, inferInstance, FiniteLaw.uniform, fun _ => c, ?_⟩
  funext f
  simp [pureCost]

theorem insert_one (D : Constraint n) (c : Cost n) :
    insertCost 1 D (pureCost c) = pureCost (c + charge D) := by
  funext f
  simp [insertCost, pureCost]

theorem insert_comm (p q : ℝ) (D E : Constraint n) (S : Background n) :
    insertCost p D (insertCost q E S) = insertCost q E (insertCost p D S) := by
  funext f
  simp only [insertCost, add_right_comm _ (charge E) (charge D)]
  ring

def coin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : FiniteLaw Bool where
  weight b := if b then p else 1-p
  nonneg b := by split <;> linarith
  total := by simp

theorem Valid.insert {S : Background n} (h : Valid S) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (D : Constraint n) : Valid (insertCost p D S) := by
  obtain ⟨Ω, hΩ, P, C, rfl⟩ := h
  refine ⟨Bool × Ω, inferInstance, (coin p hp hp').bind (fun _ => P),
    fun b => if b.1 then C b.2 + charge D else C b.2, ?_⟩
  funext f
  rw [FiniteLaw.expect_bind]
  simp [insertCost, FiniteLaw.expect, coin, add_comm]

def attenuation (a : ℝ) := 1 - exp (-a)
def loss (a u : ℝ) := -log (1 - attenuation a * u)
def weight (a : ℝ) (C : Cost n) := exp (-a * optimum C)
def potential (a : ℝ) (S : Background n) := -log (S (weight a))

theorem att_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ attenuation a := by
  unfold attenuation
  exact sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))

theorem att_lt_one (a : ℝ) : attenuation a < 1 := sub_lt_self _ (exp_pos _)

theorem attenuated_pos {a : ℝ} (ha : 0 ≤ a) {u : ℝ} (hu : u ≤ 1) :
    0 < 1 - attenuation a * u :=
  sub_pos.mpr ((mul_le_of_le_one_right (att_nonneg ha) hu).trans_lt (att_lt_one a))

theorem pure_potential (a : ℝ) (C : Cost n) :
    potential a (pureCost C) = a * optimum C := by
  simp [potential, pureCost, weight]

theorem weight_pos (a : ℝ) (C : Cost n) : 0 < weight a C := exp_pos _

def flag (A : Prop) : ℝ := if A then 1 else 0

theorem flag_unit (A : Prop) : flag A ∈ Set.Icc (0 : ℝ) 1 := by
  unfold flag
  split <;> simp

theorem weight_step (a : ℝ) (C : Cost n) (D : Constraint n) :
    weight a (C + charge D) = weight a C * (1 - attenuation a * flag (forced C D)) := by
  unfold weight
  rw [optimum_charge]
  by_cases h : forced C D
  · simp [flag, h, attenuation, mul_add, exp_add]
  · simp [flag, h]

variable {Ω : Type*} [Fintype Ω]

def mixture (P : FiniteLaw Ω) (C : Ω → Cost n) : Background n :=
  fun f => P.expect (fun x => f (C x))

theorem mixture_valid {Ω : Type} [Fintype Ω] (P : FiniteLaw Ω) (C : Ω → Cost n) :
    Valid (mixture P C) := ⟨Ω, inferInstance, P, C, rfl⟩

variable (a : ℝ) (P : FiniteLaw Ω) (C : Ω → Cost n)

theorem partition_pos : 0 < mixture P C (weight a) := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < P.weight x := by
    by_contra! h
    have hz := sum_nonpos (s := univ) (fun x _ => h x)
    rw [P.total] at hz
    norm_num at hz
  exact (mul_pos hx (weight_pos a (C x))).trans_le
    (single_le_sum (f := fun x => P.weight x * weight a (C x))
      (fun x _ => mul_nonneg (P.nonneg x) (weight_pos _ _).le) (mem_univ x))

theorem Valid.positive {S : Background n} (hs : Valid S) (a : ℝ) :
    0 < S (weight a) := by
  obtain ⟨Ω, _, P, C, rfl⟩ := hs
  exact partition_pos a P C

def tilt : FiniteLaw Ω where
  weight x := P.weight x * weight a (C x) / mixture P C (weight a)
  nonneg x := div_nonneg (mul_nonneg (P.nonneg x) (weight_pos _ _).le) (partition_pos a P C).le
  total := by
    rw [← sum_div]
    exact div_self (partition_pos a P C).ne'

theorem tilted_expect (f : Ω → ℝ) :
    (tilt a P C).expect f * mixture P C (weight a) =
      P.expect (fun x => weight a (C x) * f x) := by
  simp only [FiniteLaw.expect, tilt, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_right_comm, div_mul_cancel₀ _ (partition_pos a P C).ne', mul_assoc]

def risk (Q : FiniteLaw Ω) (C : Ω → Cost n) (D : Constraint n) :=
  Q.expect (fun x => flag (forced (C x) D))

theorem risk_unit (Q : FiniteLaw Ω) (D : Constraint n) : risk Q C D ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Q.expect_nonneg (fun _ => (flag_unit _).1),
    (Q.expect_mono (fun _ => (flag_unit _).2)).trans_eq (Q.expect_const _)⟩

theorem gain (ha : 0 ≤ a) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (D : Constraint n) :
    potential a (insertCost p D (mixture P C)) = potential a (mixture P C) +
      loss a (p * risk (tilt a P C) C D) := by
  have h : insertCost p D (mixture P C) (weight a) =
      mixture P C (weight a) * (1 - attenuation a * (p * risk (tilt a P C) C D)) := by
    have hh := tilted_expect a P C (fun x => flag (forced (C x) D))
    unfold insertCost risk mixture at *
    simp_rw [weight_step, mul_sub, mul_one, mul_left_comm (weight a _) (attenuation a),
      FiniteLaw.expect_sub, FiniteLaw.expect_mul_left]
    rw [← hh]
    ring
  unfold potential loss
  have hu := mul_le_of_le_one_right hp (risk_unit C (tilt a P C) D).2
  rw [h, Real.log_mul (partition_pos a P C).ne' (attenuated_pos ha (hu.trans hp')).ne']
  ring

end ThreeSat.Upper
