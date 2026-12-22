module
public import ThreeSat.Family.Noise
import all ThreeSat.Family.Noise
@[expose] public section


/-! No rate of convergence to the continuous survey is required. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path

structure Prepared (S : ℕ → Scheme) (r B τ : ℝ) : Prop where
  rate : τ ∈ Set.Ioo (0:ℝ) 1
  bounded : ∀ᶠ n in atTop, Bounded (S n) B
  canon : ∀ n, Canonical (S n).toFrame
  density : Tendsto (fun n => (S n).ratio) atTop (𝓝 r)
  cheap : Vanishes (fun n => (S n).penalty)
  tiny : ∀ b, Vanishes (fun n => (S n).drift b)
  waves : ∃ C : ℝ, 0 < C ∧ ∀ d b, ∀ᶠ n in atTop,
    (S n).wave 1 b d diff ≤ C*τ^d ∧ (S n).wave 0 b d clip ≤ C*τ^d

namespace Prepared
variable {r B τ : ℝ} {S : ℕ → Scheme} (h : Prepared S r B τ)
include h

theorem edits (b : Bool) : Vanishes (fun n => (S n).editCost b) := by
  have hh : Vanishes (fun n => (S n).totalBill b) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => Law.E_nonneg _ fun _ =>
      Law.E_nonneg _ fun _ => (Law.tv_range _ _).1) ?_ ((h.tiny b).times 5)
    exact h.bounded.mono fun n hn => ((S n).totalBill_le b).trans
      (mul_le_mul_of_nonneg_left (hn.cap _) ((S n).drift_nn b))
  exact Vanishes.sublinear_add B hh hh (fun _ => Law.E_nonneg _ fun _ =>
    Law.E_nonneg _ fun _ => (Law.tv_range _ _).1) fun _ ht => h.bounded.mono fun n hn =>
      ((S n).edit_bound hn.children b ht).trans_eq (by ring)

omit h in
theorem increasing {p : ℕ → ℕ → Prop} (hp : ∀ i, ∀ᶠ n in atTop, p i n) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ i, p i (m i) := by
  choose q hq using fun i => eventually_atTop.1 (hp i)
  refine ⟨fun i => (range (i+1)).sup q + i,fun i j hij =>
    Nat.add_lt_add_of_le_of_lt (Finset.sup_le fun x hx => le_sup (f := q) (range_mono (Nat.succ_le_succ hij.le) hx)) hij,
    fun i => hq i _ ?_⟩
  exact (le_sup (f := q) (mem_range.mpr (Nat.lt_succ_self i))).trans (Nat.le_add_right _ _)

theorem diagonal : ∃ m : ℕ → ℕ, StrictMono m ∧ Family (S ∘ m) r B τ := by
  obtain ⟨C,hc,hw⟩ := h.waves
  have hb := h.bounded.exists.choose_spec.pos
  have hp := h.rate.1
  have hh (n : ℕ) : ∀ᶠ k in atTop, n ≤ k ∧ Bounded (S k) B ∧ ∀ b,
      (S k).editCost b ≤ shrinking τ B ^ n ∧ ∀ d ≤ n,
        (S k).wave 1 b d diff ≤ C*τ^d ∧ (S k).wave 0 b d clip ≤ C*τ^d := by
    refine (eventually_ge_atTop n).and (h.bounded.and (eventually_all.mpr fun b =>
      ((h.edits b).eventually_le_const (by unfold shrinking; positivity)).and ?_))
    have hu := (eventually_all_finset (range (n+1))).mpr (fun d _ => hw d b)
    exact hu.mono fun k h' d hd => h' d (mem_range.mpr (Nat.lt_succ.mpr hd))
  obtain ⟨m,hu,hm⟩ := increasing hh
  have he := hu.tendsto_atTop
  exact ⟨m,hu,h.rate,fun n => (hm n).2.1,fun n => h.canon (m n),h.density.comp he,h.cheap.comp he,
    fun b => (h.tiny b).comp he,fun n b => ((hm n).2.2 b).1,C,hc,
    fun n b => ⟨(((hm n).2.2 b).2 n le_rfl).1,fun d hd => (((hm n).2.2 b).2 d hd).2⟩⟩

end Prepared
end ThreeSat.Survey
