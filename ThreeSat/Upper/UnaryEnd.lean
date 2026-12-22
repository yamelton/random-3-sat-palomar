module
public import ThreeSat.Upper.Interpolation
import all ThreeSat.Upper.Interpolation
@[expose] public section


/-!
Comparison at the unary endpoint. The invariant tests a background after
arbitrary additional deterministic requests. A conflict at a variable costs
at least one, independent of how many requests of either sign have arrived.
-/

open OAI.DilutedSpinGlass OAI.FixedClauseThreshold Finset Real
noncomputable section

namespace ThreeSat.Upper

variable {n : ℕ}

abbrev Requests (n : ℕ) := Lit n → ℕ
abbrev Gaps (n : ℕ) := Lit n → ℝ

def billing (z : Requests n) : Cost n := fun s => ∑ i, z (i, !(s i))
def bump (z : Requests n) (l : Lit n) : Requests n :=
  fun j => z j + if j = l then 1 else 0
def update (h : Gaps n) (l : Lit n) (p : ℝ) : Gaps n :=
  fun j => if j = l then (1-p)*h j else h j
def absent (h : Gaps n) (z : Requests n) (l : Lit n) : ℝ :=
  if z l = 0 then h l else 0
def factor (a : ℝ) (h : Gaps n) (z : Requests n) (i : Fin n) :=
  1 - attenuation a * ((1-absent h z (i, false)) * (1-absent h z (i, true)))
def conflict (h : Gaps n) (i : Fin n) :=
  (1 - h (i, false)) * (1 - h (i, true))

theorem billing_bump (z : Requests n) (l : Lit n) :
    billing (bump z l) = charge (litBad l) + billing z := by
  funext s
  simp only [billing, bump, sum_add_distrib, Pi.add_apply, charge, litBad]
  rw [add_comm]
  congr 1
  rw [sum_eq_single l.1]
  · rcases l with ⟨i, b⟩
    simp only
    cases b <;> by_cases hs : s i = true <;> simp_all
  · intro j _ hj
    exact if_neg (fun e => hj (congrArg Prod.fst e))
  · simp

theorem absent_other (h : Gaps n) (z : Requests n) {i : Fin n} {l : Lit n}
    (hi : i ≠ l.1) (p : ℝ) (b : Bool) :
    absent (update h l p) z (i, b) = absent h z (i, b) ∧
    absent h (bump z l) (i, b) = absent h z (i, b) := by
  have hn : (i, b) ≠ l := fun e => hi (congrArg Prod.fst e)
  simp [absent, update, bump, hn]

theorem factor_step (h : Gaps n) (z : Requests n) (a p : ℝ) (l : Lit n) :
    (1-p)*factor a h z l.1 + p*factor a h (bump z l) l.1 =
      factor a (update h l p) z l.1 := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [factor, absent, update, bump] <;> split_ifs <;> ring

theorem product_step (h : Gaps n) (z : Requests n) (a p : ℝ) (l : Lit n) :
    (1-p)*(∏ i, factor a h z i) + p*(∏ i, factor a h (bump z l) i) =
      ∏ i, factor a (update h l p) z i := by
  have hm : l.1 ∈ (univ : Finset (Fin n)) := mem_univ _
  have hx : (∏ i ∈ univ.erase l.1, factor a h (bump z l) i) =
      ∏ i ∈ univ.erase l.1, factor a h z i := by
    refine prod_congr rfl fun i hi => ?_
    have he := absent_other h z (mem_erase.mp hi).1 p
    rw [factor, (he false).2, (he true).2]
    rfl
  have hy : (∏ i ∈ univ.erase l.1, factor a (update h l p) z i) =
      ∏ i ∈ univ.erase l.1, factor a h z i := by
    refine prod_congr rfl fun i hi => ?_
    have he := absent_other h z (mem_erase.mp hi).1 p
    rw [factor, (he false).1, (he true).1]
    rfl
  rw [← mul_prod_erase _ (factor a h z) hm, ← mul_prod_erase _ (factor a h (bump z l)) hm,
    ← mul_prod_erase _ (factor a (update h l p) z) hm, hx, hy, ← factor_step]
  ring

def InUnit (h : Gaps n) := ∀ j, h j ∈ Set.Icc (0 : ℝ) 1

structure UnaryBound (a : ℝ) (S : Background n) (h : Gaps n) : Prop where
  valid : Valid S
  unit : InUnit h
  bound : ∀ z, S (fun C => weight a (C + billing z)) ≤ ∏ i, factor a h z i

theorem initial_bound {a : ℝ} (ha : 0 ≤ a) :
    UnaryBound a (pureCost (0 : Cost n)) (fun _ => 1) := by
  refine ⟨pure_valid _, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro z
  obtain ⟨s, hs⟩ := attained (billing z)
  simp only [pureCost, zero_add, weight, ← hs, billing, Nat.cast_sum, mul_sum, Real.exp_sum]
  apply prod_le_prod (fun _ _ => (exp_pos _).le)
  intro i _
  by_cases hz : z (i, !(s i)) = 0
  · cases hsi : s i <;> simp [hsi] at hz ⊢ <;> simp [factor, absent, hz]
  · have he : exp (-a * (z (i, !(s i)) : ℝ)) ≤ exp (-a) := by
      apply exp_le_exp.mpr
      have hh : (1 : ℝ) ≤ z (i, !(s i)) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      nlinarith
    refine he.trans ?_
    have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    simp only [factor, absent, attenuation]
    split_ifs <;> linarith

theorem InUnit.update {h : Gaps n} (hh : InUnit h) (l : Lit n) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : InUnit (update h l p) := by
  intro i
  unfold ThreeSat.Upper.update
  split
  · exact ⟨mul_nonneg (sub_nonneg.mpr hp1) (hh i).1,
      (mul_le_of_le_one_left (hh i).1 (sub_le_self 1 hp)).trans (hh i).2⟩
  · exact hh i

theorem UnaryBound.add {a : ℝ} {S : Background n} {h : Gaps n}
    (H : UnaryBound a S h) (l : Lit n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    UnaryBound a (insertCost p (litBad l) S) (update h l p) := by
  refine ⟨H.valid.insert hp hp1 _, H.unit.update l hp hp1, ?_⟩
  intro z
  have h1 := mul_le_mul_of_nonneg_left (H.bound z) (sub_nonneg.mpr hp1)
  have h2 := mul_le_mul_of_nonneg_left (H.bound (bump z l)) hp
  rw [← product_step]
  simp_rw [billing_bump, ← add_assoc] at h2
  exact add_le_add h1 h2

theorem InUnit.conflict {h : Gaps n} (hh : InUnit h) (i : Fin n) :
    conflict h i ∈ Set.Icc (0 : ℝ) 1 := by
  have hf := sub_nonneg.mpr (hh (i, false)).2
  have ht := sub_nonneg.mpr (hh (i, true)).2
  exact ⟨mul_nonneg hf ht,
    (mul_le_of_le_one_right hf (sub_le_self 1 (hh _).1)).trans (sub_le_self 1 (hh _).1)⟩

theorem UnaryBound.cost {a : ℝ} (ha : 0 ≤ a) {S : Background n} {h : Gaps n}
    (H : UnaryBound a S h) : (∑ i, loss a (conflict h i)) ≤ potential a S := by
  have hb (i : Fin n) : factor a h 0 i = 1 - attenuation a * conflict h i := by
    simp [factor, absent, conflict]
  have hp (i : Fin n) : 0 < factor a h 0 i := by
    rw [hb]
    exact attenuated_pos ha (H.unit.conflict i).2
  have hz : billing (0 : Requests n) = 0 := by funext s; simp [billing]
  have h0 := H.bound 0
  simp only [hz, add_zero] at h0
  have hl := Real.log_le_log (H.valid.positive a) h0
  rw [Real.log_prod _ _ (fun i _ => (hp i).ne')] at hl
  simp_rw [hb] at hl
  unfold potential loss
  rw [sum_neg_distrib]
  exact neg_le_neg hl

end ThreeSat.Upper
