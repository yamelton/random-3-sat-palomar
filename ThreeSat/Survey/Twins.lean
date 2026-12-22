module
public import ThreeSat.Survey.Decide
import all ThreeSat.Survey.Decide
@[expose] public section


/-! Synchronized sampling witnesses the two disagreement relations. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open Function

theorem cool_emit {v : Focus} (hv : v.fits) {x : Bits} (hx : event true v false x)
    (y : Bool) (he : ¬(y = false ∧ empty v.rest x)) {i : ℕ} (hi : i ∈ v.rest) :
    emit true v.board (plug v y x) i =
      if v.board.sign i = same v then if x i then .B else .C else .A := by
  rw [active_emit (d := same v) ((quiet_plug hv x _ _).mpr ⟨by simp,hx⟩)
    (mt (empty_plug hv x y).mp he) (mem_of_mem_erase hi),plug,update_of_ne (Focus.other hi)]

theorem vary {v : Focus} (hv : v.fits) (t : Row Hist) {x : Bits} (hx : event true v false x) :
    Vary act (pos true v t .B x) (pos true v t .C x) := by
  refine ⟨⟨rfl,rfl⟩,fun i hi => ?_⟩
  change i ∈ v.rest at hi
  change emit true v.board (plug v true x) i = emit true v.board (plug v false x) i ∨ _
  rw [cool_emit hv hx true (by simp) hi]
  by_cases he : empty v.rest x
  · have hh := quiet_emit ((empty_plug hv x false).mpr ⟨rfl,he⟩) (mem_of_mem_erase hi)
    by_cases hs : v.board.sign i = same v
    · exact Or.inl (by simp [hs,he i hi,hh])
    right
    have hc : v.board.sign i = !same v := by
      cases hd : v.board.sign i <;> cases ht : same v <;> simp_all
    refine ⟨quiet_act hv t he,mem_filter.mpr ⟨mem_of_mem_erase hi,hc⟩,?_,hh⟩
    exact (cool_emit hv hx true (by simp) hi).trans (if_neg hs)
  left
  exact (cool_emit hv hx false (by simp [he]) hi).symm

theorem cl_emit {v : Focus} {i : ℕ} (hi : i ∈ v.rest) (y : Bool) (x : Bits) :
    emit false v.board (plug v y x) i =
      if x i then .A else if full (v.turn i).rest (plug v y x) then .B else .C := by
  rw [emit_at (mem_of_mem_erase hi),show plug v y x i = x i from update_of_ne (Focus.other hi) _ _]
  rfl

theorem cl_empty {v : Focus} (hv : v.fits) {i : ℕ} (hi : i ∈ v.rest) (x : Bits) :
    emit false v.board (plug v false x) i = if x i then .A else .C := by
  have hn : ¬ full (v.turn i).rest (plug v false x) := by
    intro h
    simpa [plug] using h _ (Focus.returning hv hi)
  rw [cl_emit hi,if_neg hn]

theorem pass {v : Focus} (hv : v.fits) (t : Row Hist) (x : Bits) :
    Pass (pos false v t .A x) (pos false v t .C x) := by
  refine ⟨⟨rfl,rfl⟩,fun i hi => ?_⟩
  change i ∈ v.rest at hi
  let c := emit false v.board (plug v true x)
  let d := emit false v.board (plug v false x)
  have he (j) (hj : j ∈ v.rest) (h : x j = true) : c j = .A ∧ d j = .A :=
    ⟨(cl_emit hj _ _).trans (if_pos h),(cl_emit hj _ _).trans (if_pos h)⟩
  by_cases h : x i = true
  · exact Or.inl ((he i hi h).1.trans (he i hi h).2.symm)
  have hd : d i = .C := (cl_empty hv hi x).trans (if_neg h)
  by_cases ht : full (v.turn i).rest (plug v true x)
  · refine Or.inr ⟨(cl_emit hi _ _).trans ((if_neg h).trans (if_pos ht)),hd,fun j hj hji => ?_⟩
    change j ∈ v.rest at hj
    apply he j hj
    simpa only [plug,update_of_ne (Focus.other hj)] using
      ht j (mem_erase.mpr ⟨hji,mem_of_mem_erase hj⟩)
  exact Or.inl (((cl_emit hi _ _).trans ((if_neg h).trans (if_neg ht))).trans hd.symm)

structure Inside where
  v : Focus
  t : Row Hist
  p : Rates

def step (b : Bool) (u : Inside) (s : State) :=
  (response b u.v u.p s).map (pointed u.v u.t)

def Interior := Bool → Hist → Law Inside
def Supported (J : Interior) :=
  ∀ b t u, 0 < (J b t).atom u → Ready b u.v

def advice (J : Interior) : Plant.Advice := fun b t s =>
  (J b t).bind fun u => step b u s

theorem couple {Ω Γ Y : Type} (P : Law Ω) (K : Ω → Law Γ) (f g : Ω → Γ → Y)
    {R : Y → Y → Prop}
    (h : ∀ u, 0 < P.atom u → ∀ x, 0 < (K u).atom x → R (f u x) (g u x)) :
    Coupling (P.bind fun u => (K u).map (f u)) (P.bind fun u => (K u).map (g u)) R := by
  refine ⟨P.bind fun u => (K u).map fun x => (f u x,g u x),rfl,rfl,?_⟩
  intro z hz
  obtain ⟨u,hu,hh⟩ := (Law.atom_bind_pos _ _ _).mp hz
  obtain ⟨x,hx,rfl⟩ := (Law.atom_map_pos _ _ _).mp hh
  exact h u hu x hx

theorem twins {J : Interior} (h : Supported J) : Twins (advice J) act := by
  constructor
  · intro t z hz
    obtain ⟨u,hu,hh⟩ := (Law.atom_bind_pos _ _ _).mp hz
    obtain ⟨x,_,rfl⟩ := (Law.atom_map_pos (trials true u.v u.p true) (pos true u.v u.t .A) _).mp hh
    exact forced_act (h true t u hu).fits u.t x
  · intro t z hz
    obtain ⟨u,hu,hh⟩ := (Law.atom_bind_pos _ _ _).mp hz
    obtain ⟨x,hx,rfl⟩ := (Law.atom_map_pos (trials true u.v u.p false) (pos true u.v u.t .C) _).mp hh
    exact clear_act (h true t u hu).fits u.t (trials_event (cool_pos (h true t u hu) _) hx)
  · intro t
    exact couple (J true t) (fun u => trials true u.v u.p false)
      (fun u => pos true u.v u.t .B) (fun u => pos true u.v u.t .C)
      fun u hu _ hx => vary (h true t u hu).fits u.t (trials_event (cool_pos (h true t u hu) _) hx)
  · intro t
    exact couple (J false t) (fun u => trials false u.v u.p false)
      (fun u => pos false u.v u.t .A) (fun u => pos false u.v u.t .C)
      fun u hu x _ => pass (h false t u hu).fits u.t x

end ThreeSat.Survey
