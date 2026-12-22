module
public import ThreeSat.Encode.Fields
import all ThreeSat.Encode.Fields
public import ThreeSat.Encode.Bill
import all ThreeSat.Encode.Bill
@[expose] public section


/-! The numbering cancels the entropy cost of public classes. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {A B K : Type} [Fintype A] [Fintype B] {D : Plan A B K}
    {n m : ℕ} [NeZero n] [NeZero m] {c : Fin n → A} {d : Fin m → B}
    {u : A → ℕ} {v : B → ℕ}

variable [Nonempty A] [Nonempty B] {G : Law (Draft A B)} {w : ℕ}

def input (n m : ℕ) (u : A → ℕ) (v : B → ℕ) (G : Law (Draft A B)) :=
  (shuffle n u).prod ((shuffle m v).prod G)

def showPage (x : (Fin n → A) × (Fin m → B) × Draft A B) :=
  publish x.1 x.2.1 x.2.2

def output (n m : ℕ) [NeZero n] [NeZero m] (u : A → ℕ) (v : B → ℕ) (G : Law (Draft A B)) :=
  (input n m u v G).map showPage

structure Proper (D : Plan A B K) (u : A → ℕ) (v : B → ℕ) (G : Law (Draft A B)) (w : ℕ) : Prop where
  valid : ∀ g, 0 < G.atom g → Sound D u v g
  size : ∀ g, 0 < G.atom g → g.card = w

theorem prod_cases {Ω Γ : Type} {P : Law Ω} {Q : Law Γ} {z : Ω × Γ}
    (h : 0 < (P.prod Q).atom z) : 0 < P.atom z.1 ∧ 0 < Q.atom z.2 := by
  rcases z with ⟨x,y⟩
  rw [Law.prod_atom] at h
  exact ⟨pos_of_mul_pos_left h (Q.atom_nn _),pos_of_mul_pos_right h (P.atom_nn _)⟩

namespace Proper
variable (h : Proper D u v G w) (hn : ∑ a, u a = n) (hm : ∑ b, v b = m)
include hn hm

omit [NeZero n] [NeZero m] in
theorem cases_in {g : Draft A B} (hx : 0 < (input n m u v G).atom (c,d,g)) :
    hist c univ = u ∧ hist d univ = v ∧ 0 < G.atom g :=
  ⟨shuffle_pos hn (prod_cases hx).1,shuffle_pos hm (prod_cases (prod_cases hx).2).1,
    (prod_cases (prod_cases hx).2).2⟩

include h
theorem cases_out {x : Page A B n m} (hx : 0 < (output n m u v G).atom x) :
    hist x.vars univ = u ∧ x.Fits D ∧ x.order.card = w := by
  obtain ⟨⟨c,d,g⟩,hp,rfl⟩ := (Law.atom_map_pos _ _ _).mp hx
  obtain ⟨hc,hd,hg⟩ := cases_in hn hm hp
  exact ⟨hc,(h.valid g hg).page hc hd,((h.valid g hg).links hc hd).trans (h.size g hg)⟩

theorem H :
    (output n m u v G).H = (log (n.factorial:ℝ) - log (fact u)) +
      ((log (m.factorial:ℝ) - log (fact v)) + G.H) := by
  have hi := (input n m u v G).map_injective showPage (by
    rintro ⟨c,d,g⟩ ⟨c',d',g'⟩ hx hy he
    have e₁ : c = c' := congrArg Page.vars he
    have e₂ : d = d' := congrArg Page.clauses he
    subst c' d'
    obtain ⟨hc,hd,hg⟩ := cases_in hn hm hx
    have hg' := (cases_in hn hm hy).2.2
    have ee := Subset.antisymm ((h.valid g hg).pub_subset hc hd (h.valid g' hg') he)
      ((h.valid g' hg').pub_subset hc hd (h.valid g hg) he.symm)
    rw [ee])
  rw [output,hi,input,Law.prod_H,Law.prod_H,shuffle_H hn,shuffle_H hm]

theorem bound : Bound (output n m u v G) D w (D.capacity u - w) (D.terminals u)
    (D.orderCost u) where
  good _ hx := (h.cases_out hn hm hx).2.1
  links _ hx := (h.cases_out hn hm hx).2.2
  spare x hx := by
    obtain ⟨hc,hf,hw⟩ := h.cases_out hn hm hx
    rw [spare_count hc hf,hw]
  flags _ hx := (terminal_count (h.cases_out hn hm hx).1).le
  order _ hx := (order_sum (h.cases_out hn hm hx).1).le

end Proper

end ThreeSat.Encode

