module
public import ThreeSat.Model.Slots
import all ThreeSat.Model.Slots
@[expose] public section


/-! Sums over the public ranks and socket positions. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


theorem sum_cut (n M : ℕ) (h : n ≤ M) :
    (∑ i ∈ range M, ind (i < n)) = (n:ℝ) := by
  have he : (range M).filter (· < n) = range n := by
    ext i
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    omega
  unfold ind
  have H := sum_filter (s := range M) (fun i => i < n) (fun _ => (1:ℝ))
  rw [he,sum_const,card_range,nsmul_eq_mul,mul_one] at H
  refine Eq.trans ?_ H.symm
  exact sum_congr rfl fun i _ => by by_cases h : i < n <;> simp [h]

namespace Face
variable {P : Palette} (L : Face P)

theorem count_le {n : Vec L.X} {b : ℕ} (h : ∀ i, n i ≤ b^8) (a : L.A) :
    L.counts n a ≤ L.capacity b := by
  by_contra! hh
  have hv := L.range_of h (a,L.capacity b) (mem_bank.mpr hh)
  simp [potential] at hv

theorem sum_sockets {n : Vec L.X} {b : ℕ} (h : ∀ i, n i ≤ b^8)
    {s : Finset L.Port} (hs : s ⊆ L.sockets n) (f : L.Port → ℝ) :
    ∑ p ∈ s, f p = ∑ a, ∑ j ∈ L.all a, ∑ i ∈ range (L.capacity b),
      ind (((a,i),j) ∈ s) * f ((a,i),j) := by
  let S := L.potential b
  let d (x : L.V) := Side.block x (L.S.width x.1)
  have he : s ⊆ S.biUnion d := by
    intro p hp
    obtain ⟨hv,hi⟩ := (L.S.mem_slots Prod.fst).mp (hs hp)
    exact mem_biUnion.mpr ⟨p.1,L.range_of h _ hv,Side.mem_block.mpr ⟨rfl,hi⟩⟩
  let g (p : L.Port) := ind (p ∈ s)*f p
  have hv : ∑ p ∈ s, f p = ∑ p ∈ S.biUnion d, g p := by
    rw [← sum_subset he (f := g) (fun p _ hn => by simp [g,hn])]
    exact sum_congr rfl fun p hp => by simp [g,hp]
  have hd : (S : Set L.V).PairwiseDisjoint d := by
    intro x _ y _ hxy
    exact disjoint_left.mpr fun p hx hy =>
      hxy ((Side.mem_block.mp hx).1.symm.trans (Side.mem_block.mp hy).1)
  rw [hv,sum_biUnion hd]
  unfold S potential
  rw [sum_product]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold d Side.block
  rw [sum_product,sum_singleton]
  rfl

end Face
end ThreeSat.Model
