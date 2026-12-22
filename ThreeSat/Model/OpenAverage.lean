module
public import ThreeSat.Model.Ranks
import all ThreeSat.Model.Ranks
@[expose] public section

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def endTerm (W : Window T.C) (b : ℕ) (k : T.P.K) (F : T.Array → ℝ) (ψ : T.Test)
    (a : T.L.A) (j : ℕ) (z : T.Record) :=
  ind (T.L.publicTag a j = k) * T.reports W b a j F ψ z

def openSum (W : Window T.C) (b : ℕ) (k : T.P.K) (F : T.Array → ℝ) (ψ : T.Test)
    (z : T.Record) :=
  ((T.leftPool k (T.showAll z)).card:ℝ) * T.leftTest k F ψ (T.empirical W b (T.showAll z))

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem open_average (k : T.P.K) (F : T.Array → ℝ) (ψ : T.Test) :
    ∀ᶠ b in atTop, (T.sample W b).E (T.openSum W b k F ψ) =
    ∑ a, ∑ j ∈ T.L.all a, (T.sample W b).E (fun z =>
      (T.count a z.1:ℝ) * T.endTerm W b k F ψ a j z) := by
  filter_upwards [h.ordinary,h.pools,h.switch] with b ho hp hs
  let P := T.sample W b
  have hh (z : T.Record) (hz : 0 < P.atom z) (u : T.P.K) :=
    (hp _ (hz.trans_le (P.atom_le_map T.showAll z)) u).1
  have he := P.E_congr_pos (fun z hz => T.report_sum W b k F ψ z (ho z hz).1 (hh z hz k))
  refine he.trans ?_
  rw [Law.E_sum]
  apply sum_congr rfl
  intro a _
  rw [Law.E_sum]
  apply sum_congr rfl
  intro j hj
  rw [Law.E_sum]
  have hc (i : ℕ) : P.E (T.reportAt W b k F ψ ((a,i),j)) =
      P.E (fun z => ind (i < T.count a z.1) * T.endTerm W b k F ψ a j z) := by
    conv_lhs => rw [← show P.map (T.moveRecord a i) = P from hs a i,Law.E_map]
    exact P.E_congr_pos fun z hz => rank_report (hs a i) hz (ho z hz).2.1 (hh z hz) hj k F ψ
  simp_rw [hc]
  rw [← Law.E_sum]
  apply P.E_congr_pos
  intro z hz
  have hn := T.L.count_le (n := T.n z.1) (b := b) (fun u => (ho z hz).1 (T.l u)) a
  rw [← sum_mul,sum_cut (T.count a z.1) _ hn]

end Runs

end Template
end ThreeSat.Model
