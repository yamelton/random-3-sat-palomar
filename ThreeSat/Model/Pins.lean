module
public import ThreeSat.Model.Cost
import all ThreeSat.Model.Cost
public import ThreeSat.Law.Decorrelate
import all ThreeSat.Law.Decorrelate
@[expose] public section


/-!
Pins are iid queries of potential vertices, including dummies. The
index universe is constant throughout the scale interpolation.
-/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

theorem draws_map {Ω Γ : Type*} (P : Law Ω) (g : Ω → Γ) (m : ℕ) :
    (P.draws m).map (List.map g) = (P.map g).draws m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply Law.ext
    intro f
    rw [Law.draws,Law.draws,← ih]
    simp

theorem pins_map {Ω Γ : Type*} (P : Law Ω) (g : Ω → Γ) (m : ℕ) [NeZero m] :
    (Pin.pins P m).map (List.map g) = Pin.pins (P.map g) m := by
  apply Law.ext
  intro f
  simp only [Pin.pins,Law.E_map,Law.E_bind,← draws_map]

namespace Face
variable {P : Palette} (L : Face P)
def capacity (b : ℕ) := (Fintype.card L.X) * (b^8+1)
def potential (b : ℕ) : Finset L.V := univ ×ˢ range (L.capacity b)

theorem capacity_pos (b : ℕ) : 0 < L.capacity b :=
  Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)

theorem range_of {n : Vec L.X} {b : ℕ} (h : ∀ i, n i ≤ b^8) (v : L.V)
    (hv : v ∈ L.vertices n) : v ∈ L.potential b := by
  rw [potential,mem_product,mem_range]
  refine ⟨mem_univ _,lt_of_lt_of_le (mem_bank.mp hv) ?_⟩
  have he : L.counts n v.1 ≤ ∑ x, n x :=
    sum_le_sum_of_subset (filter_subset _ _)
  have ht := sum_le_sum (s := univ) (fun x _ => (h x).trans (Nat.le_succ _))
  rw [sum_const,card_univ,smul_eq_mul] at ht
  exact he.trans ht

end Face

namespace Template
variable (T : Template)

def universeAt (b : ℕ) : Finset T.V := (T.L.potential b).disjSum (T.R.potential b)
def indices (b : ℕ) := Law.draw (T.universeAt b)
def pins (b : ℕ) := Pin.pins (T.indices b) (b+1)

theorem nonempty (b : ℕ) : (T.universeAt b).Nonempty := by
  refine ⟨Sum.inl (Classical.arbitrary T.L.A,0),?_⟩
  simp [universeAt,Face.potential,T.L.capacity_pos]

theorem reverse_index (b : ℕ) : (T.indices b).map Sum.swap = T.flip.indices b := by
  apply Law.draw_bij (T.nonempty b) _ Sum.swap
  · intro y
    cases y <;> simp [universeAt,flip]
  · intro y
    cases y <;> simp [universeAt,flip]
  · intro y _
    cases y <;> rfl
  · intro y _
    cases y <;> rfl

theorem reverse_pins : T.reversePins ∘ T.pins = T.flip.pins := by
  funext b
  erw [Function.comp_apply,reversePins,pins,pins,pins_map,T.reverse_index]

theorem budget_le (b : ℕ) :
    T.budget (T.pins b) ≤ ((b:ℝ)+1) * log (Fintype.card T.X) := by
  have he := Pin.pin_mean (T.indices b) (b+1)
  rw [Nat.cast_add,Nat.cast_one] at he
  exact mul_le_mul_of_nonneg_right he
    (log_nonneg (by exact_mod_cast Fintype.card_pos (α := T.X)))

theorem small : T.SmallPins T.pins := by
  let c := log (Fintype.card T.X)
  have hc : 0 ≤ c := log_nonneg (by exact_mod_cast Fintype.card_pos (α := T.X))
  have H := ((inv_power (by decide : 7 ≠ 0) c).plus (inv_power (by decide : 8 ≠ 0) c)).lim
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hp : 0 ≤ T.budget (T.pins b) :=
    mul_nonneg (Law.E_nonneg _ (fun _ => Nat.cast_nonneg _)) hc
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_right (T.budget_le b) (by positivity)).trans_eq (by
    unfold c
    field_simp)

def factor := Fintype.card T.L.A * Fintype.card T.L.X + Fintype.card T.R.A * Fintype.card T.R.X
theorem universe_card (b : ℕ) :
    (T.universeAt b).card = T.factor * (b^8+1) := by
  simp [universeAt,Face.potential,Face.capacity,factor,add_mul,mul_assoc]


end Template
end ThreeSat.Model
