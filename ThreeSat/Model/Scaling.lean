module
public import ThreeSat.Model.Profiles
import all ThreeSat.Model.Profiles
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

variable {α : Type*} {ι κ : Type} {l : Filter α} {A S : α → ℝ} {s : α → Vec ι} {v : ι → ℝ}

theorem fast_collect [Fintype ι] (h : Fast l A S s v) (f : ι → κ) :
    Fast l A S (fun z => collect f (s z)) (aggregate f v) := by
  intro i
  simpa only [collect,aggregate,Nat.cast_sum,sum_div] using
    Near.sum (univ.filter fun j => f j = i) (fun j _ => h j)

theorem fast_shift [Fintype ι] (h : Fast l A S s v) (ht : Size l A S)
    (hv : ∀ i, 0 < v i) (u : Vec ι) :
    Fast l A S (fun z => move u (s z)) v := by
  intro i
  simpa only [sub_zero] using!
    (h i).tsub (v := fun _ => u i) (ht.const (u i)) ((h.large ht hv u).mono fun _ hz => hz i)

variable {P : Palette}

theorem Face.pools_fast (L : Face P) {u : α → Vec L.X} (h : Fast l A S u L.d) :
    Fast l A S (fun z => L.S.pools (u z)) P.e := by
  intro i
  have H := Near.sum univ (fun j (_ : j ∈ (univ : Finset L.X)) =>
    (h j).mul (Near.const (L.S.row j i:ℝ)))
  simpa only [Side.pools,Nat.cast_sum,Nat.cast_mul,sum_div,div_mul_eq_mul_div,L.balance] using H

namespace Template

variable {T : Template} {ε : ℝ} {s : α → T.Profile}

structure Scales (T : Template) (ε : ℝ) (l : Filter α) (A S : α → ℝ)
    (s : α → T.Profile) : Prop where
  range : ε ∈ Set.Ioo (0:ℝ) 1
  size : Size l A S
  fast : Fast l A S s (T.goal ε)

namespace Scales

variable (h : T.Scales ε l A S s)

include h

theorem flip : T.flip.Scales ε l A S s :=
  ⟨h.range,h.size,by rw [goal_flip]; exact h.fast⟩

theorem moved (u : T.Profile) : T.Scales ε l A S (fun n => move u (s n)) :=
  ⟨h.range,h.size,fast_shift h.fast h.size (fun i => (T.active h.range i).1) u⟩

theorem left : Fast l A S (fun z => T.n (s z)) T.L.d :=
  fun i => by simpa only [goal_l] using! h.fast (T.l i)

theorem right : Fast l A S (fun z => T.k (s z)) T.R.d :=
  h.flip.left

theorem edges : Fast l A S (fun z => T.m (s z)) (fun i => (1-ε)*T.P.e i) :=
  fun i => by simpa only [goal_e] using! h.fast (T.e i)

theorem pools : Fast l A S (fun z => T.L.S.pools (T.n (s z))) T.P.e :=
  T.L.pools_fast h.left

theorem classes : Fast l A S (fun z => T.L.counts (T.n (s z))) T.L.mass :=
  fast_collect h.left T.L.S.classOf

theorem publicEdges : Fast l A S (fun z => collect T.P.f (T.m (s z)))
    (fun j => (1-ε)*T.P.mass j) := by
  have H := fast_collect h.edges T.P.f
  simpa only [aggregate,Palette.mass,mul_sum] using! H

theorem pos : ∀ᶠ z in l, ∀ i, 0 < s z i :=
  h.fast.large h.size (fun i => (T.active h.range i).1) (fun _ => 1)

theorem edge_large (u : Vec T.P.I) : ∀ᶠ z in l, u ≤ T.m (s z) :=
  h.edges.large h.size (fun i => mul_pos (sub_pos.mpr h.range.2) (T.P.active i).1) u

theorem side : ∀ᶠ z in l, T.m (s z) ≤ T.L.S.pools (T.n (s z)) := by
  change ∀ᶠ z in l, ∀ i, T.m (s z) i ≤ T.L.S.pools (T.n (s z)) i
  rw [eventually_all]
  intro i
  have hv := (h.edges i).lim.eventually_lt (h.pools i).lim
    (mul_lt_of_lt_one_left (T.P.active i).1 (sub_lt_self _ h.range.1))
  filter_upwards [hv,h.size.top.eventually (eventually_gt_atTop 0)] with z hz ht
  exact_mod_cast ((div_lt_div_iff_of_pos_right ht).mp hz).le

theorem slack : ∀ᶠ z in l, T.slack (s z) := by
  filter_upwards [h.pos,h.side,h.flip.side,eventually_all.mpr (fun x => h.edge_large (T.L.S.row x)),
    eventually_all.mpr (fun x => h.edge_large (T.R.S.row x))] with z h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,⟨h₂,h₃⟩,h₄,h₅⟩

theorem open_left : Scaled l S (fun z => T.L.S.pools (T.n (s z)) - T.m (s z))
    (fun i => ε*T.P.e i) := by
  have H := h.pools.scaled.sub h.edges.scaled h.size.top
    (fun i => mul_le_of_le_one_left (T.P.active i).1.le (sub_le_self _ h.range.1.le))
  rwa [show T.P.e - (fun i => (1-ε)*T.P.e i) = (fun i => ε*T.P.e i) by funext; simp; ring] at H

end Scales

structure Runs (T : Template) (W : Window T.C) (ε : ℝ) : Prop where
  range : ε ∈ Set.Ioo (0:ℝ) 1
  goal : W.target = T.goal ε

namespace Runs
variable {W : Window T.C} (h : T.Runs W ε)
include h
theorem scales : T.Scales ε W.region (amp ∘ Prod.fst) (W.N ∘ Prod.fst) Prod.snd :=
  ⟨h.range,W.sizes,h.goal ▸ W.fast⟩

theorem flip : T.flip.Runs W ε :=
  ⟨h.range,h.goal.trans (goal_flip T ε).symm⟩

end Runs
end Template
end ThreeSat.Model
