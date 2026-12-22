module
public import ThreeSat.Degree.Signs
import all ThreeSat.Degree.Signs
@[expose] public section


/-! A second size bias selects a child of a pointed vertex. The
child's sign is fair relative to the parent sign, independently
of every function of the other children. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Degree


abbrev Mark := Focus × ℕ
def rest (z : Mark) := z.1.rest.erase z.2
def equalSign (z : Mark) : Bool := z.1.board.sign z.2 == same z.1

def marked (d : ℕ) := (parent (d+1)).joint fun v => Law.draw v.rest

theorem marked_E (d : ℕ) (g : Mark → ℝ) :
    (marked d).E g = (Law.draw (range (d+2))).E fun k =>
      (Law.draw ((range (d+2)).erase k)).E fun i =>
        (Network.iid (range (d+2)) fair).E fun a => g (node (d+2) k a,i) := by
  rw [marked,Law.E_joint,parent_E]
  exact Law.E_congr _ fun k => Law.E_comm (Network.iid (range (d+2)) fair)
    (Law.draw ((range (d+2)).erase k)) (fun a i => g (node (d+2) k a,i))

theorem mark_count {d k : ℕ} (hk : k ∈ range (d+2)) :
    ((range (d+2)).erase k).card = d+1 := by rw [card_erase_of_mem hk,card_range]; rfl

theorem mark_nonempty {d k : ℕ} (hk : k ∈ range (d+2)) :
    ((range (d+2)).erase k).Nonempty :=
  card_pos.mp ((Nat.succ_pos d).trans_eq (mark_count hk).symm)

theorem marked_sum (d : ℕ) (g : Mark → ℝ) :
    (parent d).E (fun v => ∑ i ∈ v.rest, g (v,i)) = d*(marked (d-1)).E g := by
  cases d with
  | zero =>
    rw [parent_E,Nat.cast_zero,zero_mul,← (Law.draw (range (0+1))).E_const 0]
    apply Law.E_congr_pos
    intro k hk
    have hh := (Law.draw_pos (show (range (0+1)).Nonempty by simp) _).mp hk
    have hz : (range (0+1)).erase k = ∅ := by
      rw [← card_eq_zero,card_erase_of_mem hh,card_range]
    simp only [node,Focus.rest,Board.ports,hz,sum_empty,Law.E_const]
  | succ d =>
    rw [Nat.add_sub_cancel,marked,Law.E_joint,parent_E,parent_E,← Law.E_scale]
    apply Law.E_congr_pos
    intro k hk
    have hm := (Law.draw_pos (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) _).mp hk
    rw [← Law.E_scale]
    apply Law.E_congr
    intro a
    have hh : (node (d+2) k a).rest.Nonempty := mark_nonempty hm
    have he : (node (d+2) k a).rest.card = d+1 := mark_count hm
    rw [Law.E_draw hh,he,mul_div_cancel₀ _ (by positivity : ((d+1:ℕ):ℝ) ≠ 0)]

variable {t : ℝ} (h : 0 < t)

def second (n : ℕ) := (count h n).bind marked

theorem shifted (n : ℕ) (g : Mark → ℝ) :
    ((frame h n).tip true).E (fun v => ∑ i ∈ v.rest, g (v,i)) =
    slope t n * (second h n).E g := by
  simp only [frame,tip,if_true,Law.E_bind,marked_sum,second]
  exact bias h n (fun d => (marked d).E g)

theorem marked_equal (d : ℕ) {g j : Mark → ℝ}
    (hg : ∀ (k i : ℕ), k ∈ range (d+2) → i ∈ (range (d+2)).erase k →
      (Network.iid (range (d+2)) fair).E (fun a => g (node (d+2) k a,i)) =
      (Network.iid (range (d+2)) fair).E (fun a => j (node (d+2) k a,i))) :
    (marked d).E g = (marked d).E j := by
  rw [marked_E,marked_E]
  apply Law.E_congr_pos; intro k hk
  have hm := (Law.draw_pos (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) _).mp hk
  exact Law.E_congr_pos _ fun i hi => hg k i hm ((Law.draw_pos (mark_nonempty hm) _).mp hi)

theorem other_sign (n : ℕ) (g : Mark → Bool → ℝ)
    (hg : ∀ d k i, k ∈ range (d+2) → i ∈ (range (d+2)).erase k →
      ∀ a b z, g (node (d+2) k (Function.update a i b),i) z = g (node (d+2) k a,i) z) :
    (second h n).E (fun z => g z (equalSign z)) =
    (second h n).E (fun z => (g z true + g z false)/2) := by
  rw [second,Law.E_bind,Law.E_bind]
  apply Law.E_congr
  intro d
  apply marked_equal
  intro k i hk hi
  obtain ⟨hne,him⟩ := mem_erase.mp hi
  rw [Network.iid,Law.E_isolate _ him,Law.E_isolate _ him]
  apply Law.E_congr
  intro a
  rw [fair_E,fair_E]
  simp only [hg d k i hk hi]
  have he (b : Bool) : equalSign (node (d+2) k (Function.update a i b),i) = (b == a k) := by
    simp [equalSign,node,same,Function.update_of_ne hne.symm]
  rw [he,he]
  cases a k <;> simp only [beq_self_eq_true,Bool.true_beq,Bool.false_beq,Bool.not_true] <;> ring

end ThreeSat.Degree
