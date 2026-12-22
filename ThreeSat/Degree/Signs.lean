module
public import ThreeSat.Degree.Frame
import all ThreeSat.Degree.Frame
@[expose] public section


/-! Generating functions for each sign, including one or two
distinguished positions. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Degree


theorem signed_row (s : Finset ℕ) (d : ℕ) (b : Bool) (x y : ℝ) :
    (Network.iid s fair).E (fun a => split s ⟨d,a⟩ b x y) = ((x+y)/2)^s.card := by
  unfold Network.iid Limits.split
  rw [Law.batch_prod _ _ (fun _ z => if z = b then x else y)]
  have he : fair.E (fun z => if z = b then x else y) = (x+y)/2 := by
    rw [fair_E]
    cases b <;> simp [add_comm]
  simp only [he,prod_const]

theorem signed_board (d : ℕ) (x y : ℝ) :
    (board d).E (fun a => split a.ports a true x y) = ((x+y)/2)^d := by
  simp only [board,Law.E_map,Board.ports,signed_row,card_range]

def node (d k : ℕ) (a : Row Bool) : Focus := ⟨⟨d,a⟩,k⟩

theorem parent_E (d : ℕ) (g : Focus → ℝ) :
    (parent d).E g = (Law.draw (range (d+1))).E fun k =>
      (Network.iid (range (d+1)) fair).E fun a => g (node (d+1) k a) :=
  Law.E_comm (Network.iid (range (d+1)) fair) (Law.draw (range (d+1))) (fun a k => g (node (d+1) k a))

theorem signed_focus (s : Finset ℕ) {k : ℕ} (hk : k ∈ s) (d : ℕ) (x y : ℝ) :
    (Network.iid s fair).E (fun a => Limits.split (s.erase k) ⟨d,a⟩ (a k) x y) =
      ((x+y)/2)^(s.erase k).card := by
  rw [Network.iid,Law.E_isolate _ hk,Law.E_comm,← fair.E_const (((x+y)/2)^(s.erase k).card)]
  apply Law.E_congr
  intro b
  rw [← signed_row (s.erase k) d b]
  apply Law.E_congr
  intro a
  rw [Function.update_self]
  apply prod_congr rfl
  intro i hi
  simp only [Function.update_of_ne (mem_erase.mp hi).1]

theorem signed_parent (d : ℕ) (x y : ℝ) :
    (parent d).E (fun v => Limits.split v.rest v.board (same v) x y) = ((x+y)/2)^d := by
  rw [parent_E,← (Law.draw (range (d+1))).E_const (((x+y)/2)^d)]
  apply Law.E_congr_pos
  intro k hk
  have hm := (Law.draw_pos (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) _).mp hk
  have hh := signed_focus _ hm (d+1) x y
  rw [card_erase_of_mem hm,card_range] at hh
  exact hh

variable {t : ℝ} (h : 0 < t)

theorem sites : Limits.Poisson (fun n => typical (frame h n)) (t/2) := by
  intro u v a b hu hv ha hb
  simp only [typical,frame,vertex,if_true,Law.E_bind,signed_board]
  exact signs h hu hv ha hb (shift 2)

theorem sockets : Limits.Poisson (fun n => pointed (frame h n)) (t/2) := by
  intro u v a b hu hv ha hb
  simp only [Limits.pointed,frame,tip,if_true,Law.E_bind,signed_parent]
  exact signs h hu hv ha hb (shift 1)

end ThreeSat.Degree
