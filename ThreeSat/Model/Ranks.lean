module
public import ThreeSat.Model.Symmetry
import all ThreeSat.Model.Symmetry
public import ThreeSat.Model.OpenTest
import all ThreeSat.Model.OpenTest
public import ThreeSat.Model.PortSum
import all ThreeSat.Model.PortSum
@[expose] public section


/-! Exchangeability implements the distinction of a uniform open
socket without a separate size-biased construction. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def reportAt (W : Window T.C) (b : ℕ) (k : T.P.K) (F : T.Array → ℝ) (ψ : T.Test)
    (p : T.L.Port) (z : T.Record) :=
  ind (p ∈ T.leftPool k (T.showAll z)) *
    (F (T.empirical W b (T.showAll z)) * ψ.eval (T.message W b (T.showAll z) (T.leftSlot p)))

def leftTest (k : T.P.K) (F : T.Array → ℝ) (ψ : T.Test) (Q : T.Array) :=
  F Q * (Q (true,k)).E ψ.eval

theorem report_sum (W : Window T.C) (b : ℕ) (k : T.P.K) (F : T.Array → ℝ)
    (ψ : T.Test) (z : T.Record) (hf : T.fitsBox b z.1)
    (hp : (T.leftPool k (T.showAll z)).Nonempty) :
    ((T.leftPool k (T.showAll z)).card:ℝ) * T.leftTest k F ψ (T.empirical W b (T.showAll z)) =
    ∑ a, ∑ j ∈ T.L.all a, ∑ i ∈ range (T.L.capacity b),
      T.reportAt W b k F ψ ((a,i),j) z := by
  let g := T.showAll z
  let Q := T.empirical W b g
  let f (p : T.L.Port) := F Q * ψ.eval (T.message W b g (T.leftSlot p))
  refine Eq.trans ?_ (T.L.sum_sockets (n := T.n z.1) (b := b) (fun u => hf (T.l u))
    (T.open_left k z) f)
  have he : T.leftTest k F ψ Q = (Law.draw (T.leftPool k g)).E f := by
    unfold f
    rw [Law.E_scale]
    rfl
  change ((T.leftPool k g).card:ℝ) * T.leftTest k F ψ Q = _
  rw [he,Law.E_draw hp,mul_div_cancel₀ _ (by exact_mod_cast hp.card_pos.ne')]

variable {T} {W : Window T.C} {b : ℕ} {a : T.L.A} {z : T.Record} {i j : ℕ}

theorem left_last (hz : T.slack z.1) (hj : j ∈ T.L.all a) (k : T.P.K) :
    (T.last a z.1,j) ∈ T.leftPool k (T.showAll z) ↔
      T.L.publicTag a j = k ∧ j ∉ (T.partOf a z).val := by
  have hh : (T.last a z.1,j) ∈ T.s z.1 :=
    (T.L.S.mem_slots Prod.fst).mpr ⟨T.end_mem hz a,mem_range.mp hj⟩
  letI : DecidableEq T.L.Port := fun x y => Classical.propDecidable (x = y)
  change (T.last a z.1,j) ∈ cell T.L.name (freeL (T.s z.1) z.2.2.2) k ↔ _
  erw [mem_cell,freeL,Finset.mem_sdiff,and_iff_right hh]
  change ((T.last a z.1,j) ∉ left z.2.2.2 ∧ T.L.publicTag a j = k) ↔
    _ ∧ j ∉ (T.matched a z.1 z.2.2.2).val
  simp only [matched,mem_filter,hj,true_and,and_comm]

theorem rank_report (hs : (T.sample W b).map (T.moveRecord a i) = T.sample W b)
    (hz : 0 < (T.sample W b).atom z) (ho : T.slack z.1)
    (hp : ∀ k, (T.leftPool k (T.showAll z)).Nonempty) (hj : j ∈ T.L.all a)
    (k : T.P.K) (F : T.Array → ℝ) (ψ : T.Test) :
    T.reportAt W b k F ψ ((a,i),j) (T.moveRecord a i z) =
      ind (i < T.count a z.1) * (ind (T.L.publicTag a j = k) * T.reports W b a j F ψ z) := by
  by_cases hi : i < T.count a z.1
  · have he := T.left_switch a i (T.showAll z) k (T.last a z.1,j)
    rw [← T.switch_view,show (T.showAll z).1 = T.summary z.1 from rfl,liftPort,
      T.switch_end a i hi,left_last ho hj] at he
    have hm := message_switch hs hz (T.leftSlot (T.last a z.1,j))
    have hq : T.moveSlot a i (T.summary z.1) (T.leftSlot (T.last a z.1,j)) =
        T.leftSlot ((a,i),j) := by
      simp only [moveSlot,liftPort,moveV,leftSlot,Sum.map_inl,T.switch_end a i hi]
    rw [hq] at hm
    rw [reportAt,he,empirical_switch hs hz hp,hm,ind_true hi,one_mul,ind_and,mul_assoc]
    rfl
  · have hn : ((a,i),j) ∉ T.leftPool k (T.showAll (T.moveRecord a i z)) := by
      intro hu
      exact hi (mem_bank.mp (((T.L.S.mem_slots Prod.fst).mp (T.open_left _ _ hu)).1))
    rw [reportAt,ind_false hn,ind_false hi,zero_mul,zero_mul]


end Template
end ThreeSat.Model
