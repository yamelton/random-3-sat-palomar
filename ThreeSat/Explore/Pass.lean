module
public import ThreeSat.Explore.Expose
import all ThreeSat.Explore.Expose
@[expose] public section


/-! Any bounded test with a limit after following one fresh edge has
the corresponding mixture as its unconditional limit. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

variable {α β : Type} {l : Filter α} {l' : Filter β} {N : α → ℝ}
    {d : α → Desk L R} {p : α → L.Port} {q : α → R.Port} {i : P.I}


def partner (d : α → Desk L R) (y : L.X) (z : α) (v : L.V) :=
  0 < (Law.draw (roll (d z).l y)).atom v

def advance (d : α → Desk L R) (q : α → R.Port) (i : P.I) (x : Head L)
    (z : α × L.V) := (d z.1).commit (z.2,x.2) (q z.1) i

namespace Regular
variable (h : Regular l N d)
include h

theorem partner_mem (y : L.X) :
    ∀ᶠ z in across l (partner d y), z.2 ∈ (d z.1).l.fresh ∧ (d z.1).l.mark z.2 = y := by
  apply eventually_across.mpr
  filter_upwards [h.large y] with a ha v hv
  exact mem_cell.mp ((Law.draw_pos (s := roll (d a).l y) (card_pos.mp ha) v).mp hv)

theorem progress (hq : ∀ᶠ z in l, q z ∈ (d z).r.pool ∧ (d z).r.color (q z) = i)
    {x : Head L} (hx : x ∈ heads L i) :
    Regular (across l (partner d x.1)) (N ∘ Prod.fst) (advance d q i x) := by
  have ha := across_left l (partner d x.1)
  apply (h.comp ha).commit
  filter_upwards [ha.eventually h.ok,ha.eventually hq,h.partner_mem x.1] with z ho hq' hp
  have hh := live ho.left ((mem_catalog (x := ⟨x,z.2⟩) (i := i)).mpr ⟨hx,hp⟩)
  exact ⟨hh.1,hq'.1,hh.2,hq'.2⟩

theorem total (i : P.I) :
    Tendsto (fun z => ∑ x ∈ heads L i, (d z).price i * ((d z).l.actors x.1:ℝ)) l (𝓝 1) := by
  rw [← mass_one L i]
  exact tendsto_finset_sum _ (fun x _ => h.price_limit x.1 i)

theorem pass (hq : ∀ᶠ z in l, q z ∈ (d z).r.pool ∧ (d z).r.color (q z) = i)
    {E : α → Scene L R → Prop} {g : Head L → ℝ}
    (ht : ∀ x ∈ heads L i, Tendsto (fun z : α × L.V => (advance d q i x z).sees (E z.1))
      (across l (partner d x.1)) (𝓝 (g x))) :
    Tendsto (fun z => (d z).sees (E z)) l (𝓝 (∑ x ∈ heads L i, weight L i x * g x)) := by
  have hl : Tendsto (fun z => (d z).lower (q z) i (E z)) l
      (𝓝 (∑ x ∈ heads L i, weight L i x * g x)) := by
    refine tendsto_finset_sum _ ?_
    intro x hx
    have hh := tendsto_mean (P := fun z => Law.draw (roll (d z).l x.1))
      (f := fun z => (d z).following (q z) i (E z) x) (ht x hx)
    exact (h.price_limit x.1 i).mul hh
  have hu := (hl.add (tendsto_const_nhds (x := (1:ℝ)))).sub (h.total i)
  rw [add_sub_cancel_right] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h.ok,hq,h.active i] with z ho he hi
    exact ho.lower_le _ he.1 he.2 hi
  · filter_upwards [h.ok,hq,h.active i] with z ho he hi
    have hh := ho.lower_le (fun w => ¬E z w) he.1 he.2 hi
    rw [Desk.sees_not,Desk.lower_not] at hh
    linarith only [hh]

end Regular
end ThreeSat.Explore
