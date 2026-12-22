module
public import ThreeSat.Transport.Grid
import all ThreeSat.Transport.Grid
public import ThreeSat.Family.Diagonal
import all ThreeSat.Family.Diagonal
@[expose] public section


/-! Uniformly small corrections with an exact target law. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Weak ThreeSat.Tree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Transport


variable {ε : ℝ} {μ : Measure Rate} [IsProbabilityMeasure μ]
  {P Q : ℕ → Law Rate}

namespace Grid
variable (G : Grid ε)

def back (Q : Law Rate) (y : Rate) :=
  ((Q.joint G.bin).fiber Prod.snd y).map Prod.fst

def move (P Q : Law Rate) (x : Rate) :=
  ((G.bin x).bind (adjust (P.bind G.bin) (Q.bind G.bin))).bind (G.back Q)

theorem exact_law (P Q : Law Rate) : P.bind (G.move P Q) = Q := by
  change ((P.bind G.bin).bind (adjust (P.bind G.bin) (Q.bind G.bin))).bind (G.back Q) = Q
  rw [adjust_target]
  ext f
  refine ((Q.joint G.bin).cond_E Prod.snd (fun _ x => f x.1)).trans ?_
  simp

theorem cost (P Q : Law Rate)
    (h : ∀ y ∈ G.centers, 0 < (Q.bind G.bin).atom y ∧
        1-stay (P.bind G.bin) (Q.bind G.bin) y ≤ ε) (x : Rate) :
    (G.move P Q x).E (fun z => |x.val-z.val|) ≤ 3*ε := by
  unfold move
  simp only [Law.E_bind]
  apply Law.E_le; intro y hy
  obtain ⟨hm,hd⟩ := G.near hy
  obtain ⟨hq,he⟩ := h y hm
  let f (y : Rate) := (G.back Q y).E (fun z => |x.val-z.val|)
  have hh : f y ≤ 2*ε := by
    apply Law.E_le (P := (Q.joint G.bin).fiber Prod.snd y)
      (f := fun z => |x.val-z.1.val|)
    rintro ⟨z,u⟩ hz
    obtain ⟨hp,hu⟩ := ((Q.joint G.bin).fiber_pos Prod.snd hq _).mp hz
    change u = y at hu
    subst u
    have hu := (G.near (((Q.joint_pos _ _).mp hp).2)).2
    exact (abs_sub_le _ y.val _).trans (by rw [abs_sub_comm y.val]; linarith)
  rw [adjust_E]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left hh (stay_ok _ _ _).1)
    (mul_le_mul_of_nonneg_left (Law.E_le _ (a := 1) ?_) (complement (stay_ok _ _ _)).1))
  · have hb := stay_ok (P.bind G.bin) (Q.bind G.bin) y
    nlinarith only [he,hb.2,G.pos]
  · intro a _
    exact Law.E_le _ fun z _ => abs_le.mpr
      ⟨by linarith only [(rate_valid x).1,(rate_valid z).2],
       by linarith only [(rate_valid x).2,(rate_valid z).1]⟩

theorem cheap (hμ : ∀ x, x ∈ μ.support) (hP : Limit P μ) (hQ : Limit Q μ) :
    ∀ᶠ n in atTop, ∀ x : Rate,
      (G.move (P n) (Q n) x).E (fun y => |x.val-y.val|) ≤ 3*ε := by
  refine ((eventually_all_finset G.centers).mpr ?_).mono (fun n hn => G.cost _ _ hn)
  intro y hy
  have hp := G.tending hP hy
  have hq := G.tending hQ hy
  have hh := G.limit_pos hμ hy
  have he := ((tendsto_const_nhds (x := (1:ℝ))).sub ((hp.min hq).div hp hh.ne'))
  rw [min_self,div_self hh.ne',sub_self] at he
  exact (hq.eventually_const_lt hh).and (he.eventually_le_const G.pos)

end Grid

def Close (K : ℕ → Rate → Law Rate) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Rate, (K n x).E (fun y => |x.val-y.val|) ≤ ε

theorem transport (hμ : ∀ x, x ∈ μ.support) (hP : Limit P μ) (hQ : Limit Q μ) :
    ∃ (m : ℕ → ℕ) (K : ℕ → Rate → Law Rate), StrictMono m ∧
      (∀ n, (P (m n)).bind (K n) = Q (m n)) ∧ Close K := by
  let G (i : ℕ) := Classical.choice (grid_exists (show 0 < 1 / ((i:ℝ)+1) by positivity))
  obtain ⟨m,hm,hu⟩ := Prepared.increasing fun i => (G i).cheap hμ hP hQ
  refine ⟨m,fun i => (G i).move (P (m i)) (Q (m i)),hm,fun n => (G n).exact_law _ _,?_⟩
  intro ε hε
  have he := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3:ℝ)
  erw [mul_zero] at he
  exact (he.eventually_le_const hε).mono fun n hn x => (hu n x).trans hn

end ThreeSat.Transport
