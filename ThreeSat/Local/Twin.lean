module
public import ThreeSat.Local.Support
import all ThreeSat.Local.Support
@[expose] public section


/-! Disagreement bounds under a coupling of the interior transitions.
A change B/C at a variable can propagate only on its free copy. At a
clause a change A/C can continue at just one child, with the others A. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}


def Coupling {Ω : Type} (P Q : Law Ω) (R : Ω → Ω → Prop) : Prop :=
  ∃ J : Law (Ω × Ω), J.map Prod.fst = P ∧ J.map Prod.snd = Q ∧
    ∀ z, 0 < J.atom z → R z.1 z.2

theorem Coupling.test {Ω Γ : Type} {P Q : Law Ω} {R : Ω → Ω → Prop}
    (h : Coupling P Q R) (K : Ω → Law Γ) (f : Ω → ℝ)
    (hf : ∀ x y, R x y → (K x).tv (K y) ≤ f y) :
    (P.bind K).tv (Q.bind K) ≤ Q.E f := by
  obtain ⟨J,rfl,rfl,hJ⟩ := h
  exact (J.tv_kernel (fun z => K z.1) (fun z => K z.2)).trans (J.E_mono_pos fun z hz =>
    hf _ _ (hJ z hz))

structure Shared (x y : Point) : Prop where
  same : focus x = focus y
  pair : away x = away y

theorem Shared.history {x y : Point} (h : Shared x y) (i : ℕ) (hi : i ∈ (focus y).rest) :
    x.1.1.2 i = y.1.1.2 i := by
  have he := h.pair
  rw [away,away,h.same] at he
  simpa only [Law.trim_val _ hi] using congrFun he i

structure Vary (w : Decision) (x y : Point)  : Prop extends Shared x y where
  stable : ∀ i ∈ (focus y).rest, x.1.2 i = y.1.2 i ∨
    (w y.1 = none ∧ i ∈ (focus y).otherSign ∧ x.1.2 i = .A ∧ y.1.2 i = .C)

structure Pass (x y : Point)  : Prop extends Shared x y where
  stable : ∀ i ∈ (focus y).rest, x.1.2 i = y.1.2 i ∨
    (x.1.2 i = .B ∧ y.1.2 i = .C ∧ ∀ j ∈ (focus y).rest, j ≠ i →
      x.1.2 j = .A ∧ y.1.2 j = .A)

structure Twins (H : Plant.Advice) (w : Decision) : Prop where
  forced : ∀ t z, 0 < (H true t .A).atom z → falseAt w z
  clear : ∀ t z, 0 < (H true t .C).atom z → ¬ falseAt w z
  vary : ∀ t, Coupling (H true t .B) (H true t .C) (Vary w)
  pass : ∀ t, Coupling (H false t .A) (H false t .C) Pass

def diffAt (L : Message M) (x y : Point) (j : ℕ) :=
  (L (x.1.1.2 j) (x.1.2 j)).tv (L (y.1.1.2 j) (y.1.2 j))

theorem Shared.eq {x y : Point} (h : Shared x y) (L : Message M) {i : ℕ}
    (hi : i ∈ (focus y).rest) (he : x.1.2 i = y.1.2 i) : diffAt L x y i = 0 := by
  simp only [diffAt,h.history i hi,he,Law.tv_self]

theorem Shared.overlap {x y : Point} (h : Shared x y) (L : Message M) :
    (inbox L x).tv (inbox L y) ≤ 1 - ∏ i ∈ (focus y).rest, (1-diffAt L x y i) := by
  rw [inbox,inbox,h.same,h.pair]
  refine (Law.tv_map _ _ _).trans ?_
  exact le_sub_comm.mpr (overlap_batch _ _ _)

theorem Shared.diff {x y : Point} (h : Shared x y) (L : Message M) :
    (inbox L x).tv (inbox L y) ≤ ∑ i ∈ (focus y).rest, diffAt L x y i := by
  rw [inbox,inbox,h.same,h.pair]
  exact (Law.tv_map _ _ _).trans (Law.batch_tv _ _)

def Separated (s : State) (L : Message M) (q : Response) :=
  ∀ t, (L t s).tv (L t .C) ≤ q t .C

theorem Pass.bound {x y : Point} (h : Pass x y) (w : Decision)
    {L : Message M} {q : Response} (hq : ∀ x s, Valid (q x s))
    (hf : ∀ t, q t .A = 1) (hl : Separated .B L q) :
    (inbox L x).tv (inbox L y) ≤ run w false q y := by
  refine (h.diff L).trans ?_
  change _ ≤ ∏ i ∈ (focus y).rest, q (y.1.1.2 i) (y.1.2 i)
  by_cases he : ∀ i ∈ (focus y).rest, x.1.2 i = y.1.2 i
  · rw [sum_eq_zero (fun i hi => h.eq L hi (he i hi))]
    exact prod_nonneg fun _ _ => (hq _ _).1
  push Not at he
  obtain ⟨i,hi,hne⟩ := he
  obtain ⟨hu,hv,hh⟩ := (h.stable i hi).resolve_left hne
  rw [sum_eq_single_of_mem i hi (fun j hj hji =>
      h.eq L hj ((hh j hj hji).1.trans (hh j hj hji).2.symm)),
    prod_eq_single_of_mem i hi (fun j hj hji => by rw [(hh j hj hji).2,hf]),
    diffAt,h.history i hi,hu,hv]
  exact hl _

theorem Vary.bound {w : Decision} {x y : Point} (h : Vary w x y)
    {L : Message M} {q : Response} (hq : ∀ x s, Valid (q x s))
    (hl : Separated .A L q) :
    (inbox L x).tv (inbox L y) ≤ report w y (run w true q y) := by
  by_cases hw : w y.1 = none
  · have hn : ¬ falseAt w y := by simp [falseAt,hw]
    simp only [report,hw,if_true,run,gate,hn,if_false,testAny]
    refine (h.overlap L).trans (sub_le_sub_left ?_ _)
    have he : ∏ i ∈ (focus y).otherSign, (1-diffAt L x y i) =
        ∏ i ∈ (focus y).rest, (1-diffAt L x y i) :=
      prod_subset (focus y).other_subset fun i hi ho => by
        rw [h.eq L hi ((h.stable i hi).resolve_right (fun hr => ho hr.2.1)),sub_zero]
    rw [← he]
    refine prod_le_prod₀ (fun _ _ => (complement (hq _ _)).1) ?_
    intro i hi
    apply sub_le_sub_left
    have hu := (focus y).other_subset hi
    rcases h.stable i hu with he|⟨_,_,ha,hc⟩
    · rw [h.eq L hu he]
      exact (hq _ _).1
    rw [diffAt,h.history i hu,ha,hc]
    exact hl _
  · rw [report,if_neg hw]
    refine (h.diff L).trans_eq (sum_eq_zero fun i hi => ?_)
    exact h.eq L hi ((h.stable i hi).resolve_right (fun hr => hw hr.1))

end ThreeSat.Network

