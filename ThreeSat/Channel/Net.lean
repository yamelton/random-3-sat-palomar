module
public import ThreeSat.Model.Fixed
import all ThreeSat.Model.Fixed
public import ThreeSat.Cavity.Tilt
import all ThreeSat.Cavity.Tilt
@[expose] public section


/-! A finite continuous quantization of posterior messages. Mesh size and
alphabet depend only on the finite palette. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model ThreeSat.Cavity
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Channel

variable {T : Template} 


variable {I : Type} [Fintype I] [Nonempty I]

def cellIndex (b : ℕ) (q : Law I) (i : I) : Fin (b+1) :=
  ⟨⌊(b:ℝ)*q.atom i⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (q.atom_le i)))⟩

omit [Fintype I] [Nonempty I] in
theorem near_cell {b : ℕ} {q p : Law I} (h : cellIndex b q = cellIndex b p) (i : I) :
    (b:ℝ) * q.atom i - (b:ℝ) * p.atom i ≤ 1 := by
  have he : ⌊(b:ℝ)*q.atom i⌋₊ = ⌊(b:ℝ)*p.atom i⌋₊ := congrArg Fin.val (congrFun h i)
  have hh := Nat.lt_floor_add_one (b*q.atom i)
  rw [he] at hh
  linarith only [hh,Nat.floor_le (mul_nonneg (Nat.cast_nonneg b) (p.atom_nn i))]

omit [Nonempty I] in
theorem same_cell {b : ℕ} {q p : Law I} (h : cellIndex b q = cellIndex b p) :
    (b:ℝ) * (2*q.tv p) ≤ Fintype.card I := by
  rw [Law.tv_sum _ _ (subset_univ _) (subset_univ _),mul_sum]
  have hi (i : I) : (b:ℝ)*|q.atom i-p.atom i| ≤ 1 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg b : 0 ≤ (b:ℝ)),← abs_mul,mul_sub,abs_le]
    exact ⟨by linarith only [near_cell h.symm i],near_cell h i⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_le_sum (s := univ) (fun i _ => hi i)

theorem net (I : Type) [Fintype I] [Nonempty I] {ε : ℝ} (he : 0 < ε) :
    ∃ U : Finset (Law I), ∀ q : Law I, ∃ p ∈ U, q.tv p < ε := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((Fintype.card I : ℝ)/(2*ε))
  have hb' : (0:ℝ) < b := lt_trans (by positivity) hb
  obtain ⟨f,hf⟩ : ∃ f : (I → Fin (b+1)) → Law I,
      ∀ q, cellIndex b (f (cellIndex b q)) = cellIndex b q := by
    refine ⟨fun y => if h : ∃ q, cellIndex b q = y then h.choose
      else Law.pure (Classical.arbitrary I), ?_⟩
    intro q
    dsimp only
    rw [dif_pos (show ∃ r, cellIndex b r = cellIndex b q from ⟨q,rfl⟩)]
    exact Exists.choose_spec (show ∃ r, cellIndex b r = cellIndex b q from ⟨q,rfl⟩)
  refine ⟨univ.image f,fun q => ⟨_,mem_image_of_mem f (mem_univ (cellIndex b q)),?_⟩⟩
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ b*2 by positivity)
  rw [mul_assoc,mul_assoc]
  exact (same_cell (hf q).symm).trans_lt ((div_lt_iff₀ (by positivity)).mp hb)

end ThreeSat.Channel
