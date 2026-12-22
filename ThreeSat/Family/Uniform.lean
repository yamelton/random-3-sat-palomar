module
public import ThreeSat.Survey.Local
import all ThreeSat.Survey.Local
@[expose] public section


/-! Uniform integrability and alphabet bounds for a finite approximant. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path

theorem power_controls (n : ℕ) :
    (n:ℝ) ≤ 5^n ∧ (n:ℝ)^2 ≤ 5^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h : (1:ℝ) ≤ 5^n := one_le_pow₀ (by norm_num)
    constructor <;> nlinarith only [ih.1,ih.2,h]

structure Bounded (S : Scheme) (B : ℝ) : Prop where
  three : 3 ≤ B
  cap : ∀ b, S.cap b ≤ 5
  usual : ∀ b, (S.vertex b).E (fun a => (5:ℝ)^a.n) ≤ B
  given : ∀ b, (S.tip b).E (fun v => (5:ℝ)^v.board.n) ≤ B

theorem padded_count (a : Board) (P : Law Configuration)
    (h : ∀ c, 0 < P.atom c → Law.Padded a.ports c) :
    (P.support.card:ℝ) ≤ 5^a.n := by
  let f (c : Configuration) : a.ports → State := fun i => c i
  have he : Set.InjOn f P.support := fun u hu v hv e =>
    (h u ((P.mem _).mp hu)).ext (h v ((P.mem _).mp hv)) fun i hi => congrFun e ⟨i,hi⟩
  have hh : P.support.card ≤ 3^a.n := by
    refine le_trans (card_le_card_of_injOn f (fun _ _ => mem_univ _) he) ?_
    erw [Finset.card_univ, Fintype.card_fun]
    simp [Board.ports,show Fintype.card State = 3 by decide]
    erw [Fintype.card_coe, Finset.card_range]
  exact_mod_cast hh.trans (Nat.pow_le_pow_left (by decide : 3 ≤ 5) _)

theorem padded_tuple (b : Bool) (a : Board) (p : Rates) {c : Configuration}
    (hc : 0 < (tuple b a p).atom c) : Law.Padded a.ports c := by
  obtain ⟨x,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hc
  exact Law.padded_trim _ _

theorem paint_card (S : Scheme) (b : Bool) (n : ℕ) (u : Star) :
    ((S.paint b n u).support.card:ℝ) ≤ 5^u.1.n := by
  apply padded_count
  intro c hc
  obtain ⟨p,_,hp⟩ := (Law.atom_bind_pos _ _ _).mp hc
  cases b
  · exact padded_tuple _ _ _ hp
  · obtain ⟨z,_,hz⟩ := (Law.atom_bind_pos _ _ _).mp hp
    exact Law.padded hz

theorem fit_card (S : Scheme) (b : Bool) (n : ℕ) (u : Star) :
    ((S.fitted b n u).support.card:ℝ) ≤ 5^u.1.n :=
  padded_count _ _ (fun _ hc => padded_tuple _ _ _ hc)

def common (B : ℝ) := B + 2 * (3 * B + B + B * B)

namespace Bounded
variable {S : Scheme} {B : ℝ} (h : Bounded S B)
include h

theorem pos : 0 < B := by linarith only [h.three]
theorem intensity (b : Bool) : Network.intensity S.beta b ≤ B :=
  (S.width b).symm.le.trans ((Law.E_mono (S.vertex b) fun a => (power_controls a.n).1).trans (h.usual b))
theorem beta : S.beta ≤ B := h.intensity true
theorem ratio : S.ratio ≤ B := by unfold Frame.ratio; linarith only [h.beta,h.pos]

theorem children : S.Children B := by
  refine ⟨h.pos.le,fun b => le_trans ?_ (h.given b)⟩
  refine Law.E_mono _ fun v => le_trans ?_ (power_controls v.board.n).2
  have hh : v.rest.card ≤ v.board.n :=
    (card_erase_le (s := v.board.ports) (a := v.root)).trans_eq (card_range _)
  gcongr

theorem size (b : Bool) : (S.tip b).E (fun v => (v.board.n:ℝ)) ≤ B :=
  (Law.E_mono (S.tip b) fun v => (power_controls v.board.n).1).trans (h.given b)

theorem rest (b : Bool) : (S.tip b).E (fun v => (v.rest.card:ℝ)) ≤ B :=
  le_trans (Law.E_mono (S.tip b) fun v => Nat.cast_le.mpr
    ((card_erase_le (s := v.board.ports) (a := v.root)).trans_eq (card_range _))) (h.size b)

theorem rest_cap (b : Bool) : (S.tip b).E (fun v => S.cap (!b)^v.rest.card) ≤ B := by
  refine le_trans ?_ (h.given b)
  refine Law.E_mono _ fun v => (pow_le_pow_left₀ (S.cap_nn _) (h.cap (!b)) _).trans ?_
  exact pow_le_pow_right₀ (by norm_num) ((card_erase_le (s := v.board.ports) (a := v.root)).trans_eq (card_range _))

theorem budget (b : Bool) (n : ℕ) : (S.build n).budget b ≤ B :=
  (Law.E_mono _ (paint_card S b n)).trans (by
    simp only [Plant.stars,Scheme.build,Frame.classes,Law.E_joint,Law.E_const]
    exact h.usual b)

theorem complexity (n : ℕ) : (S.build n).complexity ≤ common B := by
  have hb : 0 ≤ (S.build n).budget false := Law.E_nonneg _ (fun _ => by positivity)
  have he := mul_le_mul h.ratio (h.budget false n) hb h.pos.le
  change 2 * (3 * S.beta + (S.build n).budget true + S.ratio * (S.build n).budget false) ≤ _
  unfold common
  linarith only [he,h.beta,h.budget true n,h.pos]

theorem common_le : B ≤ common B := by unfold common; nlinarith only [h.pos,sq_nonneg B]

end Bounded
end ThreeSat.Survey
