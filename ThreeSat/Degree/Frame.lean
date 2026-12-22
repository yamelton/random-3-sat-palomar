module
public import ThreeSat.Degree.Truncate
import all ThreeSat.Degree.Truncate
@[expose] public section


/-! Finite signed boards and their size-biased laws. The incoming
positions at a variable are ordered, with an independent sign each. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Degree


def fair := Scale.coin (1/2)

theorem fair_E (f : Bool → ℝ) : fair.E f = (f true + f false)/2 := by
  rw [fair,Scale.coin_E (by constructor <;> norm_num)]
  ring

theorem fair_H : fair.H = log 2 := by
  have he (b : Bool) : fair.atom b = 1/2 := by
    rw [Law.atom,Law.mass,fair_E]; cases b <;> simp
  simp only [Law.H,he,Law.E_const,log_div one_ne_zero (show (2:ℝ) ≠ 0 by norm_num),
    log_one,zero_sub,neg_neg]

def board (d : ℕ) := (Network.iid (range d) fair).map (Board.mk d)

def parent (d : ℕ) := (board (d+1)).bind fun a =>
  (Law.draw (range (d+1))).map (Focus.mk a)

def columns := (Law.draw clause.ports).map (Focus.mk clause)

theorem E_parent (d : ℕ) (f : Focus → ℝ) :
    (parent d).E f = (board (d+1)).E fun a =>
      (∑ i ∈ range (d+1), f ⟨a,i⟩)/((d:ℝ)+1) := by
  simp only [parent,Law.E_bind,Law.E_map,
    Law.E_draw (nonempty_range_iff.mpr (Nat.succ_ne_zero _)),card_range,Nat.cast_succ]

theorem parent_nodes (d : ℕ) (f : ℕ → ℝ) :
    (parent d).E (fun v => f v.board.n) = f (d+1) := by
  simp only [parent,board,Law.E_bind,Law.E_map,Law.E_const]

theorem by_degree (d : ℕ) (f : Focus → ℝ) :
    (board d).E (fun a => ∑ i ∈ a.ports, f ⟨a,i⟩) = d * (parent (d-1)).E f := by
  cases d with
  | zero => simp [board,Board.ports]
  | succ d =>
    rw [Nat.add_sub_cancel,E_parent,Nat.cast_succ,← Law.E_scale]
    simp only [board,Board.ports,Law.E_map]
    exact Law.E_congr _ fun _ => (mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)).symm

theorem by_clause (f : Focus → ℝ) :
    (∑ i ∈ clause.ports, f ⟨clause,i⟩) = 3 * columns.E f := by
  rw [columns,Law.E_map,Law.E_draw (by exact ⟨0,by decide +kernel⟩),
    show clause.ports.card = 3 by simp [clause,Board.ports]]
  push_cast
  ring

variable {t : ℝ} (h : 0 < t)

def vertex (n : ℕ) (b : Bool) :=
  if b then (count h (n+2)).bind board else Law.pure clause

def tip (n : ℕ) (b : Bool) :=
  if b then (count h (n+1)).bind parent else columns

def frame (n : ℕ) : Frame where
  beta := slope t (n+1)
  pos := slope_pos h _
  vertex := vertex h n
  tip := tip h n
  three := fun a ha => by
    have hh : 0 < ind (clause = a) := ha
    by_cases he : clause = a
    · subst a; rfl
    · rw [ind_false he] at hh
      exact (lt_irrefl _ hh).elim
  palm := by
    intro b f
    cases b
    · exact by_clause _
    · change ((count h (n+2)).bind board).E _ = slope t (n+1)*((count h (n+1)).bind parent).E f
      simp only [Law.E_bind,by_degree]
      exact bias h (n+1) (fun d => (parent d).E f)

theorem canonical (n : ℕ) : Canonical (frame h n) := by
  refine ⟨rfl,fun a ha => ?_⟩
  obtain ⟨d,_,hd⟩ := (Law.atom_bind_pos (count h (n+2)) board a).mp ha
  obtain ⟨s,hs,rfl⟩ := (Law.atom_map_pos _ _ _).mp hd
  exact Law.padded hs

theorem vertices (n : ℕ) (f : ℕ → ℝ) :
    ((frame h n).vertex true).E (fun a => f a.n) = (count h (n+2)).E f := by
  simp [frame,vertex,board]

theorem tips (n : ℕ) (f : ℕ → ℝ) :
    ((frame h n).tip true).E (fun a => f a.board.n) =
      (count h (n+1)).E (fun d => f (d+1)) := by
  simp only [frame,tip,if_true,Law.E_bind,parent_nodes]

end ThreeSat.Degree

