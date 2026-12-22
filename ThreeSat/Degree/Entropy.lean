module
public import ThreeSat.Degree.Frame
import all ThreeSat.Degree.Frame
@[expose] public section


/-! Exact entropy cost, including the two equally likely signs.
Both the cost and the normalization error go to zero. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Degree


variable {t : ℝ} (h : 0 < t)

theorem count_H (n : ℕ) :
    (count h (n+1)).H = log (sumExp t (n+1)) - slope t n * log t +
      (count h (n+1)).E (fun d => log (d.factorial:ℝ)) := by
  rw [← average h n,← Law.E_mul,← (count h (n+1)).E_const (log (sumExp t (n+1))),
    ← Law.E_sub,← Law.E_add,Law.H]
  apply Law.E_congr_pos
  intro d hd
  rw [count_atom] at hd ⊢
  split
  · rw [log_div (by positivity) (positive h _).ne',log_div (by positivity) (by positivity),log_pow]
    ring
  · rename_i hn
    rw [if_neg hn] at hd
    exact (lt_irrefl _ hd).elim

theorem board_H (P : Law ℕ) :
    (P.bind board).H = P.H + P.E Nat.cast * log 2 := by
  let f (z : ℕ × Row Bool) := Board.mk z.1 z.2
  have he : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    simpa [f] using h
  change ((P.joint (fun d => Network.iid (range d) fair)).map f).H = _
  rw [Law.map_injective _ f (fun _ _ _ _ e => he e),Law.joint_H]
  simp only [Network.iid,Law.H_iid,fair_H,card_range,Law.E_mul]

theorem penalty (n : ℕ) :
    (frame h n).penalty = slope t (n+1) * (1 + log t - log (slope t (n+1))) -
      log (sumExp t (n+2)) := by
  rw [Frame.penalty,Frame.order,vertices h n (fun d => log (d.factorial:ℝ))]
  change slope t (n+1)*_ + _ - ((count h (n+2)).bind board).H = _
  rw [board_H,count_H,average]
  simp only [frame]
  ring

theorem free : Vanishes (fun n => (frame h n).penalty) := by
  simp_rw [penalty]
  have hv := (tends (t := t)).comp (shift 1)
  have he := ((exponential t).comp (shift 2)).log (Real.exp_pos _).ne'
  have hu := (hv.mul (tendsto_const_nhds.sub (hv.log h.ne') (a := 1+log t))).sub he
  rw [Real.log_exp,add_sub_cancel_right,mul_one,sub_self] at hu
  exact hu

theorem density : Tendsto (fun n => (frame h n).ratio) atTop (𝓝 (t/3)) :=
  ((tends (t := t)).comp (shift 1)).div_const 3

def envelope (t : ℝ) := 126 + 5*exp (t*4)

theorem env_three (t : ℝ) : 3 ≤ envelope t := by
  unfold envelope; linarith only [Real.exp_pos (t*4)]

theorem env_limit : ∀ᶠ n in atTop, ∀ b,
    ((frame h n).vertex b).E (fun a => (5:ℝ)^a.n) ≤ envelope t ∧
    ((frame h n).tip b).E (fun a => (5:ℝ)^a.board.n) ≤ envelope t := by
  have hu := generating h 5
  rw [show (5:ℝ)-1 = 4 by norm_num] at hu
  have hh : exp (t*4) < envelope t := by unfold envelope; linarith only [Real.exp_pos (t*4)]
  have he : exp (t*4)*5 < envelope t := by unfold envelope; linarith
  filter_upwards [(hu.comp (shift 2)).eventually_le_const hh,
    ((hu.comp (shift 1)).mul_const 5).eventually_le_const he] with n hn hm b
  cases b
  · have hk : (5:ℝ)^3 ≤ envelope t := by unfold envelope; linarith only [Real.exp_pos (t*4)]
    refine ⟨hk,?_⟩
    simpa only [frame,tip,Bool.false_eq_true,if_false,columns,clause,Law.E_map,Law.E_const] using hk
  · rw [vertices h n (fun d => (5:ℝ)^d),tips h n (fun d => (5:ℝ)^d)]
    simp_rw [pow_succ,Law.E_mul]
    exact ⟨hn,hm⟩

end ThreeSat.Degree
