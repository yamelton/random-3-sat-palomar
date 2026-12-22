module
public import ThreeSat.Law.Reweight
import all ThreeSat.Law.Reweight
public import ThreeSat.Law.Pack
import all ThreeSat.Law.Pack
@[expose] public section


/-! Working on the positive support without changing the ambient law. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Y : Type*} (P Q : Law Ω)

abbrev Live (P : Law Ω) := {x : Ω // 0 < P.atom x}

instance liveFintype (P : Law Ω) : Fintype P.Live :=
  Fintype.ofFinset P.support (P.mem)

instance liveNonempty (P : Law Ω) : Nonempty P.Live := by
  have hh := P.total
  have hs : P.support.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hh
  obtain ⟨x,hx⟩ := hs
  exact ⟨⟨x,(P.mem _).mp hx⟩⟩

theorem E_live (g : Ω → ℝ) :
    P.E g = ∑ x : P.Live, P.atom x * g x := by
  rw [P.E_eq]
  exact sum_subtype _ P.mem (fun x => P.atom x * g x)

theorem E_loc (f : P.Live → ℝ) :
    (∑ x : P.Live, P.atom x * f x) = P.E (fun x => if h : 0 < P.atom x then f ⟨x,h⟩ else 0) := by
  rw [E_live]
  exact sum_congr rfl fun x _ => by rw [dif_pos x.2]

def live (x : Ω) : P.Live :=
  if h : 0 < P.atom x then ⟨x,h⟩ else Classical.arbitrary _

theorem val_live {x : Ω} (h : 0 < P.atom x) : (P.live x).val = x := by simp [live,h]
@[simp] theorem live_val (x : P.Live) : P.live x.val = x := Subtype.ext (P.val_live x.2)

theorem live_map (f : Ω → Γ) :
    (P.map P.live).map (fun x => f x.val) = P.map f :=
  P.map_congr fun _ h => congrArg _ (P.val_live h)

theorem live_atom (x : P.Live) : (P.map P.live).atom x = P.atom x := by
  have he : (P.map P.live).map Subtype.val = P := P.live_map id
  exact ((P.map P.live).atom_inj Subtype.val_injective x).symm.trans (by rw [he])

theorem live_sum : ∑ x : P.Live, P.atom x = 1 := by
  simpa only [E_const,mul_one] using (P.E_live fun _ => 1).symm

theorem open_range (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) (x : P.Live) :
    t*P.atom x ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨mul_pos h.1 x.2,(mul_le_of_le_one_right h.1.le (P.atom_le _)).trans_lt h.2⟩

end ThreeSat.Discrete.Law
