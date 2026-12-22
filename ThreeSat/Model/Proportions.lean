module
public import ThreeSat.Model.Reversal
import all ThreeSat.Model.Reversal
@[expose] public section


/-! Colour proportions in a public pool. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


def Palette.refLaw (P : Palette) (k : P.K) : Law P.I := (P.prior k).map Subtype.val
theorem Palette.refAtom (P : Palette) (k : P.K) (i : P.I) :
    (P.refLaw k).atom i = ind (P.f i = k) * (P.e i / P.mass k) := by
  by_cases h : P.f i = k
  · rw [ind_true h,one_mul]
    exact ((P.prior k).atom_inj Subtype.val_injective (⟨i,h⟩ : P.Colour k)).trans
      (P.weight _)
  · rw [ind_false h,zero_mul,Palette.refLaw,Law.map_atom,Law.mass,← (P.prior k).E_const 0]
    exact Law.E_congr _ fun y => ind_false (fun he => h (he ▸ y.property))

namespace Template
variable (T : Template)

def composition (k : T.P.K) (i : T.P.I) (x : T.Profile) :=
  ind (T.P.f i = k) * ((T.openings x i:ℝ) / collect T.P.f (T.openings x) k)

variable {T} {z : T.Record} {ε : ℝ} {W : Window T.C} {b : ℕ}

theorem left_hidden (hv : T.Valid z.1 z.2.2) :
    hist (T.L.S.colour z.2.2.1.1) (freeL (T.s z.1) z.2.2.2) = T.openings z.1 := by
  rw [hv.fills.free_left,hv.tags.1]; rfl

theorem left_fraction (hv : T.Valid z.1 z.2.2) (k : T.P.K)
    (hp : (T.leftPool k (T.showAll z)).Nonempty) (i : T.P.I) :
    ((T.query (true,k) (T.showAll z)).map (fun p => T.colour p z)).atom i =
      T.composition k i z.1 := by
  let L := T.leftPool k (T.showAll z)
  let c := T.L.S.colour z.2.2.1.1
  let U := freeL (T.s z.1) z.2.2.2
  have he (p : T.L.Port) (hp : p ∈ U) : T.P.f (c p) = T.L.name p :=
    T.L.agrees hv.left p (freeL_sub _ _ hp)
  change (Law.draw L).mass (fun p => c p = i) = _
  rw [Law.draw_mass hp,composition,left_count hv]
  by_cases h : T.P.f i = k
  · have hh : L.filter (fun p => c p = i) = cell c U i := by
      ext p
      change p ∈ (cell T.L.name U k).filter (fun p => c p = i) ↔ _
      rw [mem_filter,mem_cell,mem_cell]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun hh => ⟨⟨hh.1,by rw [← he p hh.1,hh.2,h]⟩,hh.2⟩⟩
    rw [hh,ind_true h,one_mul]
    exact congrArg (fun n : ℕ => (n:ℝ) / collect T.P.f (T.openings z.1) k)
      (congrFun (left_hidden hv) i)
  · have hh : L.filter (fun p => c p = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp,hi⟩ := mem_filter.mp hp
      obtain ⟨hu,hk⟩ := mem_cell.mp hp
      exact h (by rw [← hi,he p hu,hk])
    rw [hh,ind_false h,card_empty,Nat.cast_zero,zero_mul,zero_div]

theorem left_barycentre {g : T.Public} (hg : 0 < (T.seen W b).atom g)
    (h : ∀ z, 0 < (T.sample W b).atom z → T.Valid z.1 z.2.2)
    (k : T.P.K) (hp : (T.leftPool k g).Nonempty) (i : T.P.I) :
    (T.empirical W b g (true,k)).E (fun q => q.atom i) =
    (T.posterior W b g).E (fun z => T.composition k i z.1) := by
  rw [empirical,Law.E_map]
  simp only [message,Law.atom,Law.mass,Law.E_map]
  rw [Law.E_comm]
  apply Law.E_congr_pos
  intro z hz
  obtain ⟨hz',rfl⟩ := posterior_cases hg hz
  exact left_fraction (h z hz') k hp i

theorem Scales.composition {α : Type*} {l : Filter α} {A S : α → ℝ} {s : α → T.Profile}
    (h : T.Scales ε l A S s) (k : T.P.K) (i : T.P.I) :
    Tendsto (fun n => T.composition k i (s n)) l (𝓝 ((T.P.refLaw k).atom i)) := by
  have H := (h.openings i).lim.div (h.publicOpen k).lim (mul_pos h.range.1 (T.P.pos k)).ne'
  rw [mul_div_mul_left _ _ h.range.1.ne'] at H
  rw [Palette.refAtom]
  refine (H.const_mul _).congr' ?_
  filter_upwards [h.size.top.eventually (eventually_gt_atTop 0)] with n hn
  exact congrArg (_ * ·) (div_div_div_cancel_right₀ hn.ne' _ _)


end Template
end ThreeSat.Model
