module
public import ThreeSat.Encode.Publish
import all ThreeSat.Encode.Publish
@[expose] public section


/-! Marginal counts and costs depend only on the class histogram. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {A B K α : Type} [Fintype A] {n m : ℕ}

theorem hist_sum {M : Type*} [AddCommMonoid M] (c : α → A) (s : Finset α) (F : A → M) :
    ∑ i ∈ s, F (c i) = ∑ a, hist c s a • F a := by
  rw [← sum_fiberwise_of_maps_to (g := c) (fun i _ => mem_univ (c i)) (fun i => F (c i))]
  apply sum_congr rfl
  intro a _
  rw [hist,← sum_const]
  exact sum_congr rfl fun _ hi => congrArg F (mem_filter.mp hi).2

def Plan.terminals (D : Plan A B K) (u : A → ℕ) :=
  ∑ a, u a * if D.terminal a then 1 else 0
def Plan.capacity (D : Plan A B K) (u : A → ℕ) := ∑ a, u a * D.width a
def Plan.orderCost (D : Plan A B K) (u : A → ℕ) :=
  ∑ a, (u a:ℝ) * log ((D.width a).factorial:ℝ)

variable {D : Plan A B K} {u : A → ℕ} {x : Page A B n m}

theorem terminal_count (hc : hist x.vars univ = u) :
    (marked (x.flags D)).card = D.terminals u := by
  have hh := sum_boole (R := ℕ) (D.terminal ∘ x.vars) univ
  rw [Nat.cast_id] at hh
  rw [Page.flag_positions,← hh,Plan.terminals]
  simpa only [hc,smul_eq_mul,Function.comp_apply] using
    hist_sum x.vars univ (fun a => if D.terminal a then 1 else 0 : A → ℕ)

theorem port_count (hc : hist x.vars univ = u) :
    (bank (x.deg D)).card = D.capacity u := by
  rw [← total_hist Prod.fst,hist_bank,Page.deg,Plan.capacity]
  simpa only [hc,smul_eq_mul] using hist_sum x.vars univ D.width

theorem order_sum (hc : hist x.vars univ = u) :
    log (fact (x.deg D)) = D.orderCost u := by
  rw [fact,Nat.cast_prod,log_prod _ _ (by
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]
  simp only [Page.deg,Function.comp_apply]
  simpa only [hc,nsmul_eq_mul,Plan.orderCost] using
    hist_sum x.vars univ (fun a => log ((D.width a).factorial:ℝ))

theorem spare_count (hc : hist x.vars univ = u) (hx : x.Fits D) :
    (x.missingL D).card = D.capacity u - x.order.card := by
  rw [Page.missingL,hx.freeR_card,port_count hc]

end ThreeSat.Encode
